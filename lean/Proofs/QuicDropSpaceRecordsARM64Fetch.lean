import Models.QuicDropSpaceRecordsARM64

namespace Quic.DropSpaceRecords.ARM64

open Arm64

theorem body_same_macos : words (Linked.retirement .macosArm) = body := by decide +kernel
theorem body_same_windows : words (Linked.retirement .windowsArm) = body := by decide +kernel

theorem body_decodes : ∀ i : Fin body.length, decode body[i.val] = some (code i.val) := by
  decide +kernel

theorem fetchAt {memory : Memory} {base : Word} (image : ImageAt base memory body)
    (i : Fin body.length) :
    program.fetchMem memory (addr base i.val) = some (code i.val) := by
  obtain ⟨align, exec, bytes⟩ := image i
  unfold Program.fetchMem program
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, align, exec, Bool.not_true, bytes, body_decodes]
  rfl

theorem Fetched.append {a b : List Event} {s t u : State}
    (first : Fetched s a t) (suffix : Fetched t b u) : Fetched s (a ++ b) u := by
  induction first with
  | done => exact suffix
  | step running fetch tail ih =>
    rw [List.append_assoc]
    exact .step running fetch (ih suffix)

theorem stepAt {base : Word} {s t : State} (i : Fin body.length)
    (pc : s.pc = addr base i.val) (running : s.status = .Running)
    (image : ImageAt base s.mem body) (effect : program.evalInst (code i.val) s = t) :
    Fetched s (observe s (code i.val)) t := by
  have f := fetchAt image i
  rw [← pc] at f
  have h := Fetched.step running f (show Fetched (program.evalInst (code i.val) s) [] t by
    rw [effect]; exact .done t)
  simpa only [List.append_nil] using h

theorem nextAddr (base : Word) (i : Nat) : addr base i + 4 = addr base (i + 1) := by
  rw [addr, addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end Quic.DropSpaceRecords.ARM64
