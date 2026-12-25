"""Last step of the workflow. Reads the output of `lake env lean LLAxioms.lean` and prints one RESULT line.
Exit code 1 if a main theorem is missing, if an axiom other than the three standard ones is used (a proof with `sorry` uses `sorryAx`),
or if the number of answers differs from the number of `#print axioms` lines."""
import os, re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = """RadialSolution.eq_zero RadialSolution.eq_zero_Ioo RadialSolution.integral_identity Data.identity_on Data.Reg.identity
Data.Reg.deformed_nonneg_iff Data.Reg.deformed_nonneg Exterior.H_pos Exterior.f'_pos Exterior.q_mem
convexOn_one_div_iff no_growing_scalar_mode no_growing_scalar_mode_of_convex MasterSolution.simple_form flux_eq
horizon_of_regular LovelockHole.exterior LovelockHole.no_growing_scalar_mode LovelockHole.convexity_eq LovelockHole.brane_no_growing_scalar_mode
M_square M_square_flat M_square_flat_zero gaussBonnet_no_growing_scalar_mode einstein_no_growing_scalar_mode
schwarzschild_exterior no_growing_vector_mode no_growing_tensor_mode V_schwarzschild einstein_identity""".split()
here = os.path.dirname(os.path.abspath(__file__))
text = " ".join(open(sys.argv[1], encoding="utf-8").read().split())
asked = [l for l in open(os.path.join(here, "LLAxioms.lean"), encoding="utf-8") if l.startswith("#print axioms")]
found = {m[0]: {a.strip() for a in m[1].split(",")} for m in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)}
found.update({name: set() for name in re.findall(r"'(\S+)' does not depend on any axioms", text)})
bad = ["missing: " + t for t in MAIN if "Lovelock." + t not in found]
bad += [f"{t} uses {', '.join(sorted(a - ALLOWED))}" for t, a in sorted(found.items()) if a - ALLOWED]
if len(found) != len(asked): bad.append(f"{len(asked)} theorems asked for, {len(found)} answers")
for b in bad: print(b)
print("RESULT LEAN " + (f"FAILED ({len(bad)} problems)" if bad else f"ALL PASSED: {len(found)} theorems, among them the {len(MAIN)} main ones, only the three standard axioms"))
sys.exit(1 if bad else 0)
