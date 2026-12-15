import Proofs.QuicOnStreamResetARM64Tick

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

theorem inside_more {r q : Region} (h : Within r q) {a : Address} {n : Nat} (f : inside r a n) :
    inside q a n :=
  ⟨Nat.le_trans h.2.1 f.1,Nat.le_trans f.2 h.2.2⟩

theorem childRead (f : Private c s) (r : Region)
    (scope : r ∈ [c.d.d.b.ram,c.d.d.b.input,c.d.d.b.frame os.profile])
    (a : Address) (n : Nat) (fit : inside r a n) : s.mem.canRead a n = true := by
  apply f.readable
  simp only [List.mem_cons,List.not_mem_nil,or_false] at scope
  rcases scope with rfl | rfl | rfl
  · exact c.read _ (by simp) _ _ fit
  · exact c.read _ (by simp) _ _ fit
  · exact c.read _ (by simp) _ _ (inside_more c.loans.frameIn (inside_more c.loans.privateIn fit))

theorem childWrite (f : Private c s) (r : Region)
    (scope : r ∈ [c.d.d.b.result,c.d.d.b.frame os.profile])
    (a : Address) (n : Nat) (fit : inside r a n) : s.mem.canWrite a n = true := by
  rw [f.writeable]
  apply c.write c.d.frame (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at scope
  rcases scope with rfl | rfl
  · exact inside_more c.loans.outputIn fit
  · exact inside_more c.loans.privateIn fit

structure Ready (c : Call os) (s : State) : Prop where
  mem : Private c s
  pc : s.pc = c.d.d.b.entry
  live : s.status = .Running
  sp : s.sp = c.d.d.b.low + 32
  state : reg s 0 = c.d.d.b.state
  input : reg s 1 = c.d.d.b.handle
  output : reg s 2 = c.d.d.b.output
  link : reg s 30 = c.d.d.b.ret

theorem admittedImage (m : Private c s) :
    Lookup.Loaded (c.d.adjusted (header s.mem c.d.d.b.state)) s.mem.read8 := by
  have read := childImage c.d _ (Kept.loaded (Private.kept m))
  exact ⟨read.setup,read.caller,read.child⟩

noncomputable def child (h : Ready c s) : Child os := by
  let m := h.mem
  refine ⟨c.d.adjusted (header s.mem c.d.d.b.state),s,admittedImage m,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try dsimp only [Data.adjusted]
  · exact lookupImage (Private.kept m)
  · exact slotImage (Private.kept m)
  · exact ((Private.kept m).executable _ _).trans c.exec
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
  · exact childRead m
  · exact childWrite m

theorem entered (h : Ready c s) : ∃ t es, Ran c (child h) t es :=
  invoke _ (Private.agree h.mem) rfl

end Quic.OnStreamReset.ARM64
