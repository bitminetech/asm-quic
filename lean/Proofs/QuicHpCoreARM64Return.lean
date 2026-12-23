import Proofs.QuicHpCoreARM64Invoke

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Quic.HkdfExtract (atByte within)
open Quic.TPWrite.ARM64.Access (Retained)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
variable {os : OS} {base : Address} {s t u : State} {scope : BorrowScope}

structure Resumed (base : Address) (s u : State) : Prop where
  pc : u.pc = base + 112
  sp : u.sp = staging s
  live : u.status = .Running
  status : reg u 0 = 0
  dst : reg u 20 = reg s 2
  stable : Stable s u.mem
  output : ∀ i : Fin 16, u.mem.read8 (atByte (staging s + 64) i.val) =
    (expected (pointers s) s.mem.read8)[i].toBitVec

theorem survive (e : Entry os base s) (h : Issued os base s t) (eff : Returned s t u)
    (run : ScopedReturn (childPC os base) scope t u (wrapperSuccessEvents t)) : Stable s u.mem := by
  have kept : Retained t.mem u.mem :=
    ⟨fun _ impossible => (impossible trivial).elim,run.run.keeps_permissions,run.run.keeps_read⟩
  refine ⟨Quic.StreamAdvance.ARM64.MemoryFrame.trans h.fixed.stable.keep kept,?_⟩
  intro x hx
  refine (eff.frame x ?_ ?_).trans (h.fixed.stable.frame x hx)
  all_goals
    have lo := e.room
    unfold protectedAt free stackFree at hx
  · have low : (wrapperStackRegion t).base = bottom s := by
      change t.sp - 1424 = _
      rw [h.sp]
      unfold staging bottom;bv_omega
    rw [Crypto.Baseline.Region.Contains,low,e.low]
    change ¬(_ ∧ x.toNat < s.sp.toNat-1616+1424)
    omega
  · have addr : reg t 3 + 8 = atByte (bottom s) 1472 := by
      rw [h.output]
      unfold staging atByte bottom;bv_omega
    change ¬ within (reg t 3 + 8) 32 x
    rw [addr,within,e.stack.index (by decide),e.low]
    omega

theorem Issued.invoke (h : Issued os base s t) (e : Entry os base s) (g : Grants os base s scope) :
    ∃ u, ScopedReturn (childPC os base) scope t u (wrapperSuccessEvents t) ∧
      (wrapperSuccessEvents t).length ≤ wrapperSuccessBudget 16 ∧ Resumed base s u := by
  obtain ⟨u,run,len,eff⟩ := (h.ready e g).invoke
  have saved : reg u 20 = reg t 20 := eff.abi.saved ⟨3,by decide⟩
  refine ⟨u,run,len,eff.abi.pc.trans h.ret,eff.abi.stack.trans h.sp,eff.abi.running,
    eff.status,saved.trans h.mask,survive e h eff run,?_⟩
  intro i
  have addr : reg t 3 + 24 = staging s + 64 := by rw [h.output,BitVec.add_assoc];rfl
  have byte := eff.bytes i
  rw [addr] at byte
  exact byte

#print axioms Issued.invoke

end Quic.HpCore.ARM64
