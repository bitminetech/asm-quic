import Proofs.QuicOnAckX86TidyEntry
import Expected.QuicRingTidyX86Trace

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

open Quic.RingTidy.X86_64 (TraceEvent Fetched scanTrace publicTrace finishTrace traceRetire traceGuard traceProbe)
open Quic.DetectLoss.Registered (Ring)

abbrev TidyLog := List Quic.RingTidy.X86_64.TraceEvent

def tidyReturn (base ret : Address) (es : TidyLog) (s t : Cpu) :=
  Fetched base es s t ∧ t.rip = ret ∧ ∀ e ∈ es, e.1 ≠ ret

def tidyRaw (base ret : Address) (s t : Cpu) :=
  ∃ es, tidyReturn base ret es s t

def tidyTrace (b : Buffers) (r : DetectLoss.Registered.Ring) (n : Nat) (m : Bytes) (p : Profile) : TidyLog :=
  let base := b.child .tidy
  let ptr := b.connection + 2200
  [(base, 3, some (ptr, 8), none), (base + 3, 4, some (ptr + 8, 8), none),
   (base + 7, 4, some (ptr + 16, 8), none)] ++
  (RingTidy.X86_64.scanTrace base (infoWord b r) (recordLive b r m) r.capacity r.head n ++
   [(base + 55, 4, none, some (ptr + 8, 8)), (base + 59, 4, none, some (ptr + 16, 8)),
    (base + 63, 2, none, none), (base + 65, 1, some (childSP p b, 8), none)])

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

theorem TidyStart.trace (h : TidyStart a r n m slots s) (e : Loaded l a) :
    publicTrace (a.b.child .tidy) s = tidyTrace a.b r n m os.profile := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  rw [publicTrace,finishTrace,cap,hd,num,h.address,h.metadata,h.sp,
    tidyScanEq _ _ _ _ _ _ _ (h.shape.start h.nonempty) (h.recordBit e)]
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

theorem tidyFirst (e : Loaded l a) (z : TidyEnv a) (ev : Quic.RingTidy.X86_64.TraceEvent)
    (hit : ev ∈ tidyTrace a.b r n m os.profile) : ev.1 ≠ resume a.b .tidy := by
  have bound := tidyLocal _ _ _ _ _ _ hit
  have atCode : (tidyCode a.b).Contains ev.1 := by
    have inside := tidyHit z.valid (i := (ev.1 - a.b.child .tidy).toNat) bound
    change (tidyCode a.b).Contains (a.b.child .tidy + BitVec.ofNat 64 _) at inside
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at inside
    exact inside
  intro eq
  rw [eq] at atCode
  exact z.separate _ (e.geometry.site (d := 843) (by rw [size os];decide)) atCode

end Quic.OnAck.X86_64
