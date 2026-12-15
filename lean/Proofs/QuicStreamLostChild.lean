import Proofs.QuicStreamLostPublic

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open Quic.RangesAdd.Registered (Entered Runs Loans Linked listLoan safe)
variable {p : Profile} (d : Data p)

def window (p : Profile) := (childEdge p).call ++ (childEdge p).continuation

theorem Data.edge (i : Nat) (hi : i < (window p).length) :
    (branch p).off+i < (text p).length ∧
      (text p)[(branch p).off+i]? = (window p)[i]? := by
  have all : ∀ j : Fin (window p).length,
      (branch p).off+j.val < (text p).length ∧
      (text p)[(branch p).off+j.val]? = (window p)[j.val]? := by
    cases p <;> decide +kernel
  exact all ⟨i,hi⟩

def Data.unchangedCode (n : ByteMemory) :=
  ∀ i < (text p).length, n (d.b.entry.toNat+i) = d.m (d.b.entry.toNat+i)

theorem Data.childLinked {n : ByteMemory}
    (args : RangesAdd.requestAt n (d.b.arg p).toNat = lostRange d.s d.q)
    (code : d.unchangedCode n) :
    Linked p d.childLoad n (d.b.child p) := by
  have h := d.valid.loaded (d.b.code p) (by simp)
  have fit : d.b.entry.toNat + (text p).length ≤ 2^64 := h.1
  have short : (branch p).off + (window p).length ≤ (text p).length := by
    cases p <;> decide +kernel
  refine ⟨d.loaded.callee, childEdge p,(registered p).2,d.loaded.nested,?_,?_,?_⟩
  · change d.childLoad.actualCall.toNat + (window p).length ≤ 2^64
    rw [d.childPC,d.callOffset];omega
  · intro a inside mem
    apply h.2.1 a
    · have size := d.childBytes args
      simp only [Region.Contains,listLoan,size] at inside
      simp only [Buffers.child,d.listBase] at inside
      change d.b.state.toNat ≤ a.toNat ∧ a.toNat < d.b.state.toNat+352
      omega
    · change d.childLoad.actualCall.toNat ≤ a.toNat ∧
        a.toNat < d.childLoad.actualCall.toNat+(window p).length at mem
      rw [d.childPC,d.callOffset] at mem
      change d.b.entry.toNat ≤ a.toNat ∧ a.toNat < d.b.entry.toNat+(text p).length
      omega
  · intro i hi
    change i < (window p).length at hi
    obtain ⟨pos,eq⟩ := Data.edge (p := p) i hi
    change n (d.childLoad.actualCall.toNat+i) = (window p)[i]
    rw [d.childPC,d.callOffset,Nat.add_assoc,code _ pos]
    rw [List.getElem?_eq_getElem pos,List.getElem?_eq_getElem hi] at eq
    exact (d.loaded.image.2 _ pos).trans (Option.some.inj eq)

variable {f : RangesAdd.Registered.Model p} {a : f.Entry}

structure ChildResult (d : Data p) (f : RangesAdd.Registered.Model p) (a : f.Entry)
    (es : List Obs) (t : f.State) : Prop where
  entered : Entered f d.childLoad a
  run : Runs f d.childLoad a es t
  done : f.complete d.childLoad a t
  scope : ∀ o ∈ es, safe p f.image (f.before a) (f.layout d.childLoad a) o.fetch ∧
    ∀ e ∈ o.data, safe p f.image (f.before a) (f.layout d.childLoad a) e
  bound : es.length ≤ f.bound
  abi : f.abi d.childLoad a t
  zero : f.status t = 0
  output : ∀ i, d.outside i → f.after a t i = d.output i
  nested : Nested f d.key es

theorem Data.invoke
    (child : Quic.Baseline.Equal (RangesAdd.Registered.requirements f))
    (size : f.image.length = calleeSize p)
    (layout : f.layout d.childLoad a = d.b.child p)
    (entry : f.admitted d.childLoad a)
    (h : StreamLost.Prepared d.m (f.before a) d.b.state.toNat (d.b.arg p).toNat d.s d.q)
    (before : ∀ i, d.outside i → f.before a i = StreamLost.mark d.m d.b.state.toNat d.s d.q i) :
    ∃ es t, ChildResult d f a es t := by
  have entered : Entered f d.childLoad a := ⟨entry,layout.symm ▸ d.childLoans size h⟩
  have total : RangesAdd.Registered.Terminates f := child.terminationAndBounds
  obtain ⟨es,t,run,done⟩ := total.1 _ _ entered
  have output := child.referenceOutput.1 _ _ _ _ entered run done
  have status := child.referenceStatus _ _ _ _ entered run done
  have abi := child.callingConvention.2 _ _ _ _ entered run done
  have scope := child.memoryBounds.1 _ _ _ _ entered run
  refine ⟨es,t,entered,run,done,scope,total.2 _ _ _ _ entered run,abi,?_,?_,?_⟩
  · dsimp only [RangesAdd.Registered.result] at status
    rw [layout] at status
    simp only [Buffers.child,d.listBase,h.status] at status
    exact status
  · dsimp only [RangesAdd.Registered.result] at output
    rw [layout] at output
    simp only [Buffers.child,d.listBase] at output
    intro i hi
    rw [output]
    exact h.result (before i hi)
  · unfold Nested
    rw [if_pos (show d.key.needed = true from h.needed)]
    refine ⟨_,a,t,entered,layout,h.args,?_,run,done⟩
    change active (f.before a) (d.b.state+128).toNat = _
    rw [d.listBase]
    exact h.same.entries h.small

end Quic.StreamLoss.Registered
