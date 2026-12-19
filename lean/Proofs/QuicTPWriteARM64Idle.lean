import Proofs.QuicTPWriteARM64Cursor

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog0 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 48,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 52,4,[(.read,b.config+80,8)]⟩]

theorem Cursor.select0 (h : Cursor a m xs 48 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 1 x.idle).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog0 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 0 1 x.idle xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 1 x.idle) 124 t := by
  have g := e.geometry
  have w := input.idleWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog0 a.b) := by
    unfold selectLog0
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd2800021 s
  have r0 := site12 e p0
  have p1 : At a u1 52 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opf9402a82 u1
  have r1 := site13 e p1 (p1.frame.read e _ _ (by
    change reads os.profile a.b (reg s 20+80) 8
    rw [h.carry.config]
    exact w.scope))
  have p2 : At a u2 56 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog0 a.b) s u2 := by
    unfold selectLog0
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 0) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  have value : reg u2 2 = BitVec.ofNat 64 x.idle.val := by
    change s.mem.read64 (reg s 20+80) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 1) (v := x.idle) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

end Quic.TPWrite.ARM64
