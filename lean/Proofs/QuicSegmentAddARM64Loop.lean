import Proofs.QuicSegmentAddARM64Bump


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


variable {m : Bytes} {g : Gap} {node i n : Nat}

def copyLog (b : Buffers) (q : Request) (g : Gap) (node : Nat) : Nat → Nat → List Event
  | _, 0 => []
  | i, n+1 => (transferLog b q g node i ++ bumpLog b) ++ copyLog b q g node (i+1) n

theorem copyLength (b : Buffers) (q : Request) (g : Gap) (node i n : Nat) :
    (copyLog b q g node i n).length = 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyLog,List.length_append,ih]
    change 6 + 6*n = _
    omega

theorem copyLoop (e : Loaded load a) (room : Space a.b a.x.request g node)
    (c : CopyAt a s 216 m g node i i) (lt : i < g.length) (eq : i+n = g.length) :
    ∃ t, Runs a (copyLog a.b a.x.request g node i n) s t ∧
      Scoped os.profile a.b (copyLog a.b a.x.request g node i n) ∧
      CopyAt a t 240 m g node g.length g.length := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,r,d⟩ := transfer e room lt c
    obtain ⟨v,q,next⟩ := bump e room lt d
    have scope := (transferScope e room lt).append (bumpScope e)
    rw [copyLog]
    by_cases more : i+1 < g.length
    · rw [if_pos more] at next
      obtain ⟨t,w,f,done⟩ := ih next more (by omega)
      exact ⟨t,(r.append q).append w,scope.append f,done⟩
    · rw [if_neg more,show i+1 = g.length by omega] at next
      rw [show n = 0 by omega,copyLog,List.append_nil]
      exact ⟨v,r.append q,scope,next⟩

def resumeLog (b : Buffers) : List Event :=
  [⟨b.entry + 240,4,[]⟩,
   ⟨b.entry + 244,4,[]⟩]

theorem resumeScope (e : Loaded load a) : Scoped os.profile a.b (resumeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resumeWalk (e : Loaded load a) (room : Space a.b a.x.request g (g.freshNode m))
    (c : CopyAt a s 240 m g (g.freshNode m) g.length g.length) :
    ∃ t, Runs a (resumeLog a.b) s t ∧
      Iteration a t 56 (g.after a.x.request a.x.data m) g.stop (g.freshNode m) := by
  have h := c.active
  have eq : readPtr a.b a.x.request g g.length = a.b.data + BitVec.ofNat 64 (a.x.request.source g.stop) := by
    rw [readPtr,←lengthWord room.next]
    exact sourceStep _ _ room.low (Nat.le_of_lt room.next)
  have src := c.source
  rw [eq] at src
  have p := h.atPC
  let u61 := opaa1a03f5 s
  have r60 := site60 e p
  have p61 : At a u61 244 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r61 := site61 e p61
  let next := op17ffffd1 u61
  have dest : next.pc = a.b.entry + BitVec.ofNat 64 56 := by
    change u61.pc + (-188) = _
    rw [p61.pc]
    unfold buffers
    bv_omega
  have run := r60.append r61
  have atNext : At a next 56 := ⟨dest,p.live,p.frame⟩
  exact ⟨next,run,⟨atNext,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,c.state,c.limit,c.locals.stop,src,c.link,c.arena⟩

end Quic.SegmentAdd.ARM64
