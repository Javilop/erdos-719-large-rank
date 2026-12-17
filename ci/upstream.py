"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "SuperSauer.normalize",
    "SuperSauer.conditional_sum",
    "SuperSauer.rounding",
    "SuperSauer.isolation",
    "SuperSauer.extract_set",
    "SuperSauer.two_common",
    "SuperSauer.one_external",
    "SuperSauer.Light.heavy",
    "SuperSauer.level_bill",
    "SuperSauer.dyadic",
    "SuperSauer.Light.bound_cheap",
    "SuperSauer.Light.truncate",
    "SuperSauer.reduce_all",
    "SuperSauer.repair_one",
    "SuperSauer.move_inside",
    "SuperSauer.joint_eq",
    "SuperSauer.Cap.local_size",
    "SuperSauer.Cap.joint_le",
    "SuperSauer.no_high",
    "SuperSauer.marginal",
    "SuperSauer.deletion_choice",
    "SuperSauer.assemble",
    "SuperSauer.finite_cover",
    "SuperSauer.cover_of_cap",
    "Sauer.erdos_719_of_cover",
    "SuperSauer.erdos_719_of_cap",
    "SuperSauer.log_choice",
    "SuperSauer.factor_estimate",
    "SuperSauer.choose_marginal",
    "SuperSauer.face_cover_from_density",
    "SuperSauer.erdos_719_from_density",
    "SuperSauer.AffineCap.line_two",
    "SuperSauer.AffineCap.nonsquare",
    "SuperSauer.AffineCap.line_formula",
    "SuperSauer.AffineCap.fibre_bound",
    "SuperSauer.AffineCap.gate",
    "SuperSauer.AffineCap.cap_of_good",
    "SuperSauer.AffineCap.retain",
    "SuperSauer.AffineCap.pr_singular",
    "SuperSauer.AffineCap.pr_unclear",
    "SuperSauer.AffineCap.zero_dispersion",
    "SuperSauer.AffineCap.short_bound",
    "SuperSauer.AffineCap.level_many",
    "SuperSauer.AffineCap.affine_rich",
    "SuperSauer.AffineCap.rich_dense",
    "SuperSauer.AffineCap.lift_cap",
    "SuperSauer.AffineCap.label_bad",
    "SuperSauer.AffineCap.enlarge",
    "SuperSauer.AffineCap.size_field",
    "SuperSauer.AffineCap.cube_rich",
    "SuperSauer.AffineCap.field_losses",
    "SuperSauer.AffineCap.available_cut",
    "SuperSauer.AffineCap.many_yield",
    "SuperSauer.AffineCap.final_loss",
    "SuperSauer.AffineCap.affine_all",
    "SuperSauer.AffineCap.density_input",
    "SuperSauer.face_cover_large_rank",
    "SuperSauer.erdos_719_large_rank",
    "SuperSauer.LogGain.chord",
    "SuperSauer.LogGain.min_yield",
    "SuperSauer.LogGain.small_cut",
    "SuperSauer.LogGain.large_cut",
    "SuperSauer.LogGain.cut_data",
    "SuperSauer.LogGain.target_small",
    "SuperSauer.LogGain.enough",
    "SuperSauer.LogGain.survives",
    "SuperSauer.LogGain.fixed_density",
    "SuperSauer.LogGain.freely",
    "SuperSauer.LogGain.few_states",
    "SuperSauer.LogGain.at_vertex",
    "SuperSauer.LogGain.total_states",
    "SuperSauer.LogGain.large_indep",
    "SuperSauer.LogGain.triangle_extraction",
    "SuperSauer.LogGain.mean_triple",
    "SuperSauer.LogGain.sparse",
    "SuperSauer.LogGain.deletion",
    "SuperSauer.LogGain.mean_cost",
    "SuperSauer.LogGain.triangle_cost",
    "SuperSauer.LogGain.survive_col",
    "SuperSauer.LogGain.improve",
    "SuperSauer.LogGain.graph_extraction",
    "SuperSauer.LogGain.quartic",
    "SuperSauer.LogGain.Range.reserve",
    "SuperSauer.LogGain.Range.ticket_cap",
    "SuperSauer.LogGain.Range.tri_loss",
    "SuperSauer.LogGain.triangle_count",
    "SuperSauer.LogGain.shared_cost",
    "SuperSauer.LogGain.degree_cost",
    "SuperSauer.LogGain.pair_cost",
    "SuperSauer.LogGain.all_triangles",
    "SuperSauer.LogGain.heavy",
    "SuperSauer.LogGain.dyadic",
    "SuperSauer.LogGain.truncate",
    "SuperSauer.LogGain.reduce_all",
    "SuperSauer.LogGain.joint_le",
    "SuperSauer.LogGain.deletion_choice",
    "SuperSauer.LogGain.finite_cover",
    "SuperSauer.LogGain.factor_loss",
    "SuperSauer.LogGain.choose_log",
    "SuperSauer.LogGain.enough_density",
    "SuperSauer.LogGain.logarithmic_explicit",
    "SuperSauer.LogGain.decomposition_margin",
    "SuperSauer.LogGain.erdos_719_explicit",
    "SuperSauer.LogGain.logarithmic_saving"
}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "Transfer.lean").read_text()
    scope = "∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(statement(source, r"erdos_719_from_density \(source : DensityInput\)") == scope + body,
            "Unexpected large-rank range or missing explicit input")
    full = (formal / "Full.lean").read_text()
    require(statement(full, "erdos_719_large_rank") == scope + body,
            "Unexpected large-rank range or additional hypothesis")
    require(statement(full, "face_cover_large_rank") ==
            statement(source, r"face_cover_from_density \(source : DensityInput\)"),
            "Unexpected change to the face-cover theorem")
    exp = (formal / "Explicit.lean").read_text()
    scope_exp = "∀ r : ℕ, 2^1024 ≤ r+1 → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(statement(exp, "erdos_719_explicit") == scope_exp + body,
            "The explicit theorem must have only the threshold in place of r ≥ 2")
    require(statement(exp, "logarithmic_explicit") ==
            "∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 2^(1024*d) ≤ r+1 → ∀ (n : ℕ) (F M : Family (Fin n)), "
            "Uniform (r+1) F → MaximalSize F M → ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧ "
            "C.card + 3*d*M.card ≤ (r+3)*M.card", "Unexpected explicit covering statement")
    require(statement(exp, "decomposition_margin") ==
            "∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 2^(1024*d) ≤ r+1 → ∀ (n : ℕ) (H M : Family (Fin n)), "
            "H.IsUniform r → MaximalSize (simplices H r) M → ∃ D : Finset (Finset (Fin n)), "
            "H.IsCompleteHypergraphDecomposition r D ∧ D.card + 3*(d-1)*M.card ≤ "
            "Hypergraph.cliqueExtremalNumber n r (r+1)", "Unexpected decomposition margin")
    log = (formal / "Logarithmic.lean").read_text()
    require(statement(log, "logarithmic_saving") ==
            "∀ c : ℝ, 0 < c → c < 15/1024 → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → "
            "∀ (n : ℕ) (F M : Family (Fin n)), Uniform (r+1) F → MaximalSize F M → "
            "∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧ "
            "(C.card:ℝ) ≤ ((r:ℝ)+1-c*(log ((r:ℝ)+1) / log 2)) * M.card",
            "Unexpected change to the logarithmic theorem")
    print("Explicit Erdős threshold and conclusion, decomposition margin and both cover bounds checked.")
    print(f"Five definitions and the large-rank conclusion match Formal Conjectures at {rev}.")
    print("Both conclusions in Full.lean have no density hypothesis.")

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
