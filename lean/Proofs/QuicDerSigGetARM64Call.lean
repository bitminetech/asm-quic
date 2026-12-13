import Proofs.QuicDerSigGetARM64Integer
import Proofs.QuicDerSigGetLinked

set_option maxRecDepth 10000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.DerIntGet (Access address)
open Quic.Put24.Contract (Load)

theorem callStep {os : OS} {outer inner : Load os.profile} {s : State} {site : Nat}
    (incoming : Incoming outer) (linked : Nested outer inner site)
    (which : site = 116 ∨ site = 152) (live : s.status = .Running)
    (image : HasImage outer.actualEntry s.mem) (pc : s.pc = address outer.actualEntry site) :
    ∃ t, StableExecutes outer.actualEntry (integerActual outer) [⟨s.pc, none, none⟩] s t ∧
      t.pc = inner.actualEntry ∧ t.readReg64 .lr = Quic.DerIntGet.callReturn inner ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ i : BitVec 5, i ≠ 30 → t.regs.read i = s.regs.read i := by
  have callLength : os.profile.callLength = 4 := by cases os <;> rfl
  have distance : integerDistance os.profile = 256 := by cases os <;> rfl
  have target : inner.actualEntry = outer.actualEntry - 256 := by
    rw [linked.2.2.2.1, actualIntegerDistance incoming, distance]
    rfl
  have link : Quic.DerIntGet.callReturn inner = address outer.actualEntry (site+4) := by
    rw [Quic.DerIntGet.callReturn, linked.2.2.2.2, callLength, Quic.DerIntGet.address_add]
  obtain ⟨delta, fetched, nextPC⟩ :
      ∃ delta : Int,
        fetch outer.actualEntry (integerActual outer) s = some (false, .bl delta) ∧
        s.pc + BitVec.ofInt 64 delta = inner.actualEntry := by
    rcases which with rfl | rfl
    · refine ⟨-372, fetchImage image ⟨29, by decide⟩ pc, ?_⟩
      rw [pc, target]
      simp [address]
      bv_omega
    · refine ⟨-408, fetchImage image ⟨38, by decide⟩ pc, ?_⟩
      rw [pc, target]
      simp [address]
      bv_omega
  refine ⟨_, ⟨.next live fetched (.stop _), ?_⟩, ?_, ?_, rfl, rfl, live, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro i _ _ hi
    change i ≠ 30#5 at hi
    simp [eval, Program.evalInst, execInstWithSvc, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write, hi]
  · simpa [eval, Program.evalInst, execInstWithSvc, State.setPC, State.writeReg64] using nextPC
  · simp [eval, Program.evalInst, execInstWithSvc, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, pc, link, address, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i hi
    have apart : i ≠ 30#5 := hi
    simp [eval, Program.evalInst, execInstWithSvc, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write, apart]

end Quic.DerSigGet.ARM64
