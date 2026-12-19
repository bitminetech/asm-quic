import Proofs.QuicOnLossTimerX86TidyAdmit
import Expected.QuicOnLossTimerX86TidyRun
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.RingTidy.X86_64 (TraceEvent Fetched scanTrace publicTrace finishTrace traceRetire traceGuard traceProbe)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes} {base ret : Address}

theorem tidyUnique {l l' : TidyLog} {u : Cpu} (left : tidyReturn base ret l s t)
    (right : tidyReturn base ret l' s u) : t = u := by
  obtain ⟨path,stop,prior⟩ := left
  induction path generalizing l' u with
  | done =>
    obtain ⟨other,_,early⟩ := right
    cases other with
    | done => rfl
    | next => exact False.elim (early _ List.mem_cons_self stop)
  | next running read step rest ih =>
    obtain ⟨other,finish,early⟩ := right
    cases other with
    | done => exact False.elim (prior _ List.mem_cons_self finish)
    | next _ read' step' rest' =>
      have eq := Option.some.inj (read.symm.trans read')
      cases eq
      have same := step.symm.trans step'
      cases same
      exact ih ⟨rest',finish,fun _ he => early _ (List.mem_cons_of_mem _ he)⟩
        stop (fun _ he => prior _ (List.mem_cons_of_mem _ he))

theorem tidyScanEq (b : Address) (f : Nat → Address) (x y : Nat → Bool) (cap head n : Nat)
    (lt : head < cap) (agree : ∀ j < cap, x j = y j) :
    scanTrace b f x cap head n = scanTrace b f y cap head n := by
  induction n generalizing head with
  | zero => rfl
  | succ n ih =>
    have next : RingTidy.advanceHead cap head < cap := by
      unfold RingTidy.advanceHead
      split <;> omega
    rw [scanTrace,scanTrace,agree _ lt,ih _ next]

theorem TidyStart.trace (h : TidyStart a r n m s) (e : Loaded load a) :
    publicTrace (a.b.child .tidy) s = tidyTrace a.b r n m os.profile := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  rw [publicTrace,finishTrace,cap,hd,num,h.address,h.metadata,h.sp,
    tidyScanEq _ _ _ _ _ _ _ h.shape.first (h.live e)]
  rfl

def TidyLocal (b : Address) (xs : List Quic.RingTidy.X86_64.TraceEvent) : Prop := ∀ e ∈ xs, (e.1-b).toNat < 66

private theorem tidyAppend (b : Address) (x y : List Quic.RingTidy.X86_64.TraceEvent) : TidyLocal b (x ++ y) ↔ TidyLocal b x ∧ TidyLocal b y := by
  simp only [TidyLocal,List.mem_append]
  exact ⟨fun h => ⟨fun e a => h e (.inl a),fun e a => h e (.inr a)⟩,
    fun h e a => a.elim (h.1 e) (h.2 e)⟩

private theorem pad (b x : Address) : (b+x-b).toNat = x.toNat := by
  rw [BitVec.add_comm b,BitVec.add_sub_cancel]

theorem tidyScan (b : Address) (f : Nat → Address) (a : Nat → Bool) (cap head n : Nat) :
    TidyLocal b (scanTrace b f a cap head n) := by
  induction n generalizing head with
  | zero => simp only [TidyLocal,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,scanTrace,traceGuard,pad] <;> simp
  | succ n ih =>
    rw [scanTrace,tidyAppend,tidyAppend]
    refine ⟨?_,?_,?_⟩
    · simp only [TidyLocal,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,traceGuard,pad] <;> simp
    · simp only [TidyLocal,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,traceProbe,pad] <;> simp
    · split
      · simp [TidyLocal]
      rw [tidyAppend]
      refine ⟨?_,ih _⟩
      unfold traceRetire
      split <;> simp only [TidyLocal,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,pad] <;> simp

theorem tidyLocal (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) (p : Profile) :
    TidyLocal (b.child .tidy) (tidyTrace b r n m p) := by
  unfold tidyTrace
  dsimp only
  rw [tidyAppend,tidyAppend]
  refine ⟨?_,tidyScan _ _ _ _ _ _,?_⟩ <;> simp only [TidyLocal,List.forall_mem_cons,BitVec.sub_self,pad] <;> simp

theorem tidyFirst (e : Loaded load a) (z : TidyEnv a) (ev : Quic.RingTidy.X86_64.TraceEvent)
    (hit : ev ∈ tidyTrace a.b r n m os.profile) : ev.1 ≠ a.b.resume os.profile 2 := by
  have bound := tidyLocal _ _ _ _ _ _ hit
  have atCode : (tidyCode a.b).Contains ev.1 := by
    have inside := region_hit z.valid (i := (ev.1 - a.b.child .tidy).toNat) bound
    change (tidyCode a.b).Contains (a.b.child .tidy + BitVec.ofNat 64 _) at inside
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at inside
    exact inside
  intro eq
  rw [eq,resume2] at atCode
  exact z.separate _ (e.geometry.site (d := 139) (by rw [size];decide)) atCode

end Quic.OnLossTimer.X86_64
