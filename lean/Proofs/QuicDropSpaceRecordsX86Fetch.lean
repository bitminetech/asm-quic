import Models.QuicDropSpaceRecordsX86_64
import X86.Theorems

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2.2
def off (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

theorem offsetFits (i : Fin encodings.length) : off i < 255 :=
  (by decide +kernel : ∀ j : Fin encodings.length, off j < 255) i

theorem tableBound (i : Fin encodings.length) : off i + (inst i).len ≤ body.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, off j + (inst j).len ≤ body.length) i

def chunk (i : Fin encodings.length) :=
  (List.range (inst i).len).map (fun j => body[off i+j]!)

theorem lookup (i : Fin encodings.length) :
    encodings.find? (fun row => row.1 == off i) = some (off i,chunk i,inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    encodings.find? (fun row => row.1 == off j) = some (off j,chunk j,inst j)) i

theorem fetchImage (b : Val) (s : Cpu) (i : Fin encodings.length)
    (img : Image b s.mem) (pc : s.rip = addr b (off i)) :
    fetchBody b s = some (inst i) := by
  have ptr : s.rip - b = BitVec.ofNat 64 (off i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits i;omega),lookup]
  have same : liveBytes s.mem s.rip (inst i).len = chunk i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr b (off i)) j = addr b (off i+j) := by
      simp [addr,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

end Quic.DropSpaceRecords.X86_64
