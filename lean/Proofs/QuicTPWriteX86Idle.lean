import Proofs.QuicTPWriteX86Cursor

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog0 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 32,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 37,5,[(.read,b.config+80,8)]⟩]

theorem Cursor.select0 (h : Cursor a m xs 32 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 1 x.idle).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog0 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 0 1 x.idle xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 1 x.idle) 108 t := by
  have g := e.geometry
  have w := input.idleWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog0 a.b) := by
    unfold selectLog0
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opbe01000000 s
  have r0 := site10 e p0
  have p1 : At a u1 37 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 5 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op498b542450 u1
  have r1 := site11 e p1
  have p2 : At a u2 42 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 5 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog0 a.b) s u2 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc] at run
    unfold selectLog0
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 0) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have value : u2.regs.rdx = BitVec.ofNat 64 x.idle.val := by
    change s.mem.readSize .q (s.regs.r12+80) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 1) (v := x.idle) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

end Quic.TPWrite.X86_64
