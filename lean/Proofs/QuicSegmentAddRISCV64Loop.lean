import Proofs.QuicSegmentAddRISCV64Bump


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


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
    (c : CopyAt a s 168 m g node i i) (lt : i < g.length) (eq : i+n = g.length) :
    ∃ t, Runs a (copyLog a.b a.x.request g node i n) s t ∧
      Scoped .linuxRV a.b (copyLog a.b a.x.request g node i n) ∧
      CopyAt a t 186 m g node g.length g.length := by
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
  [⟨b.entry + 186,2,[]⟩,
   ⟨b.entry + 188,4,[]⟩]

theorem resumeScope (e : Loaded load a) : Scoped .linuxRV a.b (resumeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resumeWalk (e : Loaded load a) (room : Space a.b a.x.request g (g.freshNode m))
    (c : CopyAt a s 186 m g (g.freshNode m) g.length g.length) :
    ∃ t, Runs a (resumeLog a.b) s t ∧
      Iteration a t 60 (g.after a.x.request a.x.data m) g.stop (g.freshNode m) := by
  have h := c.active
  have eq : readPtr a.b a.x.request g g.length = a.b.data + BitVec.ofNat 64 (a.x.request.source g.stop) := by
    rw [readPtr,←lengthWord room.next]
    exact sourceStep _ _ room.low (Nat.le_of_lt room.next)
  have src := c.source
  rw [eq] at src
  have p64 : At (a := a) load s 186 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs64 : HasWord s 24 (BitVec.ofNat 64 g.stop) := c.locals.stop
  obtain ⟨r64,p65⟩ := one_add e p64 (by decide) (lhs := 0) (rhs := 24) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs64 rfl
  rw [show (0 : Address) + (BitVec.ofNat 64 g.stop) = BitVec.ofNat 64 g.stop from BitVec.zero_add _] at r64 p65
  let u65 := regStep load.actualEntry 186 s 19 (BitVec.ofNat 64 g.stop)
  change At (a := a) load u65 188 at p65
  obtain ⟨r65,next⟩ := one_jal e p65 (by decide) (dest := 60)
    (-128) rfl (pc_relative _ _ rfl) (by decide)
  have run := r64.append (r65)
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have step : HasWord u65 19 (BitVec.ofNat 64 g.stop) := word_set (validReg _ (by decide)) _
  refine ⟨jumpStep load.actualEntry 188 u65 (address load.actualEntry 60),?_,
    ⟨?_,h.frame.mem next.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,c.arena⟩
  · unfold resumeLog;rw [e.entry];exact run
  · rw [e.entry];exact next.pc
  · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((c.state).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((c.limit).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (step) (by decide) (by decide)
  · exact jump_keeps ((src).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((c.link).regKeep (by decide)) (by decide) (by decide)

end Quic.SegmentAdd.RISCV64
