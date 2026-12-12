import Expected.QuicStreamCreditX86_64Baseline
import Proofs.QuicStreamCreditBaseline

namespace Quic.StreamCredit.X86_64
open X86 Baseline

set_option maxRecDepth 4096

theorem executes_deterministic {base stop : Address} {s t u : Cpu} {es fs : List Access}
    (left : Executes base stop es s t) (right : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done s ret =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ nonret => exact False.elim (nonret ret)
  | next live nonret fetched tail ih =>
    cases right with
    | done _ ret => exact False.elim (nonret ret)
    | next _ _ fetched' tail' =>
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

def sites : List (Nat × (List UInt8 × Instr)) := offsets.zip encodings

theorem decodeSites : (sites.all fun (offset, bytes, ins) =>
    width offset = bytes.length ∧
    (image.drop offset).take bytes.length = bytes ∧
    decode bytes = some ins ∧
    offset + bytes.length ≤ image.length) = true := by
  decide +kernel

theorem fetch_at (base : Address) (s : Cpu) (offset : Nat) (bytes : List UInt8) (ins : Instr)
    (position : s.rip = address base offset) (loaded : HasImage base s.mem)
    (known : (offset, bytes, ins) ∈ sites) : fetch base s = some ins := by
  obtain ⟨widthEq, images, decodes, extent⟩ := of_decide_eq_true (List.all_eq_true.mp decodeSites _ known)
  unfold fetch
  rw [position, show address base offset - base = BitVec.ofNat 64 offset by
    unfold address; bv_omega]
  have small : offset < 2^64 := by
    have length : image.length = 169 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, widthEq, ← decodes, ← images]
  apply congrArg decode
  apply List.ext_getElem
  · simp
  · intro i left right
    rw [List.getElem_map, List.getElem_range]
    have inside : offset + i < image.length := by simp at left; omega
    have hload := loaded (offset + i) inside
    rw [show address (address base offset) i = address base (offset + i) by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc], hload]
    simp only [List.getElem_take, List.getElem_drop, getElem!_pos image (offset + i) inside]

end Quic.StreamCredit.X86_64
