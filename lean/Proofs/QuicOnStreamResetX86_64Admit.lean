import Proofs.QuicOnStreamResetX86_64Tick

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

theorem callerCanon (c : Call os) {a : Address} (hit : c.d.code.Contains a) : canonical a = true :=
  c.canon _ (by simp [Data.texts]) _ hit

theorem childCanon (c : Call os) (r : Region)
    (scope : r ∈ [c.d.d.b.ram,c.d.d.b.input,c.d.d.b.result,c.d.d.b.stack os.profile,
      c.d.d.b.incoming os.profile c.d.d.e,c.d.d.b.code os.profile .stream,c.d.d.b.callee os.profile])
    (a : Address) (hit : r.Contains a) : canonical a = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at scope
  rcases scope with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c.canon _ (by simp) _ hit
  · exact c.canon _ (by simp) _ (c.loans.inEvent.sub hit)
  · exact c.canon _ (by simp) _ (c.loans.frameIn.sub (c.loans.outputIn.sub hit))
  · exact c.canon _ (by simp) _ (c.loans.frameIn.sub (c.loans.childIn.sub hit))
  · apply callerCanon c
    have size : (c.d.d.b.incoming os.profile c.d.d.e).size = 32 := by
      rw [c.d.site];cases os <;> rfl
    unfold Region.Contains at hit ⊢
    rw [childStart,size] at hit
    rw [width]
    change c.d.entry.toNat ≤ _ ∧ _ < c.d.entry.toNat + 63
    omega
  · exact c.canon _ (by simp [Data.texts]) _ hit
  · exact c.canon _ (by simp [Data.texts]) _ hit

theorem resume (c : Call os) : c.d.d.b.ret = c.d.entry + 28 := by
  rw [childReturn]
  cases os <;> change c.d.entry+23+5 = _ <;> rw [BitVec.add_assoc] <;> rfl

theorem childRet (c : Call os) : canonical c.d.d.b.ret = true := by
  apply callerCanon c
  rw [resume]
  exact member (i := 28) (c.loans.text c.d.code (by simp [Data.texts])).1 (by rw [width];decide)

structure Ready (c : Call os) (s : Cpu) : Prop where
  mem : Private c s
  pc : s.rip = c.d.d.b.entry
  live : s.ms = none
  sp : s.regs.rsp = c.d.d.b.low + 16
  state : s.regs.rdi = c.d.d.b.state
  input : s.regs.rsi = c.d.d.b.handle
  output : s.regs.rdx = c.d.d.b.output
  link : s.mem.readSize .q (c.d.d.b.low + 16) = c.d.d.b.ret
  direction : s.flags.df = false

theorem admittedImage (m : Private c s) :
    Lookup.Loaded (c.d.adjusted (header s.mem c.d.d.b.state)) s.mem.read := by
  have read := childImage c.d _ (Kept.loaded (Private.kept m))
  exact ⟨read.setup,read.caller,read.child⟩

noncomputable def child (h : Ready c s) : Child os := by
  let m := h.mem
  refine ⟨c.d.adjusted (header s.mem c.d.d.b.state),s,admittedImage m,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try dsimp only [Data.adjusted]
  · exact h.pc
  · exact h.live
  · exact h.sp
  · exact h.state
  · exact h.input
  · exact h.output
  · exact h.link
  · exact (m.read64 (c.d.d.b.table .stream) (c.loans.quietWord c.d.d.tableWord.1)).trans c.table
  · exact (m.read64 (c.d.d.b.count .stream) (c.loans.quietWord c.d.d.countWord.1)).trans c.count
  · exact (m.read64 c.d.d.b.handle c.loans.cleanHandle).trans c.handle
  · exact h.direction
  · exact childCanon c
  · exact childRet c

theorem entered (h : Ready c s) : ∃ t es, Ran c (child h) t es :=
  invoke _ (Private.agree h.mem) rfl

end Quic.OnStreamReset.X86_64
