import Proofs.QuicSegmentAddX86Bump


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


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
      CopyAt a t 237 m g node g.length g.length := by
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
  [⟨b.entry + 237,5,[(.read,frameBase b + 24,8)]⟩,
   ⟨b.entry + 242,5,[]⟩]

theorem resumeScope (e : Loaded load a) : Scoped os.profile a.b (resumeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 237) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 24,8) from .inr (.inr (.inr (localCell e (d := 24) (by decide) (by decide)).read))))) ?_
  refine Scoped.cons (g.observed (d := 242) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resumeWalk (e : Loaded load a) (room : Space a.b a.x.request g (g.freshNode m))
    (c : CopyAt a s 237 m g (g.freshNode m) g.length g.length) :
    ∃ t, Runs a (resumeLog a.b) s t ∧
      Iteration a t 48 (g.after a.x.request a.x.data m) g.stop (g.freshNode m) := by
  have h := c.active
  have eq : readPtr a.b a.x.request g g.length = a.b.data + BitVec.ofNat 64 (a.x.request.source g.stop) := by
    rw [readPtr,←lengthWord room.next]
    exact sourceStep _ _ room.low (Nat.le_of_lt room.next)
  have src := c.source
  rw [eq] at src
  have p := h.atPC
  let u69 := op4c8b642418 s
  have r68 := site68 e p
  have p69 : At a u69 242 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have dest : u69.rip + 5 + (-199) = a.b.entry + BitVec.ofNat 64 48 := by
    rw [p69.pc]
    unfold buffers
    bv_omega
  have r69 := site69 e p69 (by rw [dest];exact canonicalSite e 48 (by decide))
  let next := ope939ffffff u69
  have run := r68.append r69
  simp only [observe,p.pc,p69.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,h.stack,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  have stop : u69.regs.r12 = BitVec.ofNat 64 g.stop := by
    change s.mem.readSize .q (s.regs.rsp+24) = _
    rw [h.stack,read_word _ (frameBase a.b + 24) (localCell e (d := 24) (by decide) (by decide)).fit]
    exact c.locals.stop
  have atNext : At a next 48 := ⟨dest,p.live,p.frame⟩
  exact ⟨next,run,⟨atNext,h.stack,h.bank,h.ambient,h.out⟩,c.state,c.limit,stop,src,c.link,c.arena⟩

end Quic.SegmentAdd.X86_64
