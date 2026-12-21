import Proofs.QuicStreamTellHeapWindow
import Proofs.QuicStreamTellFront
import Proofs.QuicStreamTellOpenMemory
import Proofs.QuicStreamDropRxView

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree.Registered (Event Model)
open Quic.StreamFree.Registered (submem subvalid wordAt)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
    {m t u : Bytes} {slots : List (Nat × Address)} {off : Nat}

def heapKey (p : Profile) (b : Buffers) (calls : Calls p)
    (h : Heap (localBytes b m) b.extent) (off : Nat) : HeapFree.Registered.Public :=
  ⟨heapArgs p b calls,off,h.start,h.top,(· ∈ h.blocks),h.freeList⟩

def freedMemory (b : Buffers) (h : Heap (localBytes b m) b.extent) (off : Nat) : Bytes :=
  fun i => if b.arena.toNat ≤ i ∧ i < b.arena.toNat+b.extent then
    HeapFree.after h off (i-b.arena.toNat) else m i

theorem Installed.view (bank : Installed p b m t slots) (g : Geometry p b) :
    ∀ i < b.extent, localBytes b t i = localBytes b m i := by
  intro i hi
  have addr : (b.arena+BitVec.ofNat 64 i).toNat = b.arena.toNat+i :=
    offset_nat g.state (w := 1) hi (by decide)
  have eq := bank.state g (b.arena+BitVec.ofNat 64 i)
    (by simp only [Region.Contains,Buffers.state,addr];omega)
  rwa [addr] at eq

theorem Installed.releaseWord (bank : Installed p b m t slots)
    (small : off < 2^64) (hit : (releaseSlot p,BitVec.ofNat 64 off) ∈ slots) :
    HeapFree.Registered.offsetWord t (heapArgs p b calls) = off := by
  have eq := congrArg BitVec.toNat (bank.value _ _ hit)
  have bound : HeapAlloc.readLE t (cell p b (releaseSlot p)).toNat 8 < 2^64 :=
    StreamDropRx.readLE_bound _ _ _
  rw [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
  exact eq

theorem Installed.released (bank : Installed p b m t slots) (g : Geometry p b)
    (h : Heap (localBytes b m) b.extent) (view : ∀ i < b.extent, localBytes b t i = localBytes b m i)
    (output : ∀ i, u i = if b.arena.toNat ≤ i ∧ i < b.arena.toNat+b.extent then
      HeapFree.after (StreamDropRx.viewHeap h view) off (i-b.arena.toNat) else t i) :
    Installed p b (freedMemory b h off) u slots := by
  refine ⟨?_,?_,bank.aligned⟩
  · intro v away
    rw [output,freedMemory]
    split
    · exact StreamDropRx.viewAfter h view off _ (by omega)
    · exact bank.outside v away
  · intro d v hit
    refine (sameWord g.scratch (bank.aligned _ _ hit).1 ?_).trans (bank.value d v hit)
    intro w hw
    rw [output,if_neg]
    exact fun inside => (List.pairwise_cons.mp g.apart).1 _ (by simp) w inside
      (submem (Geometry.scratchStack p b) hw)

theorem freedView (b : Buffers) (h : Heap (localBytes b m) b.extent) (off : Nat) :
    ∀ i < b.extent, localBytes b (freedMemory b h off) i = HeapFree.after h off i := by
  intro i hi
  rw [localBytes,freedMemory,if_pos (by omega),Nat.add_sub_cancel_left]

theorem PublishedList.release {initial : Bytes} {s : State} {q : Request} {start : Nat}
    (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (h : Heap (localBytes b m) b.extent) (off : Nat) :
    PublishedList b initial (freedMemory b h off) start q s := by
  apply lst.advance g _ rfl rfl
  intro v miss
  exact if_neg miss

structure HeapSeen (model : Model p) (key : HeapFree.Registered.Public) (es : HeapLog) : Prop where
  run : ∃ l s t, model.entry l s ∧ model.run l s es t ∧
    HeapFree.Registered.publicKey (model.before s) (model.buffers l s) (model.heap l s) = key

theorem HeapSeen.same {model : Model p} {key : HeapFree.Registered.Public} {es fs : HeapLog}
    (one : HeapSeen model key es) (two : HeapSeen model key fs)
    (verified : Equal (HeapFree.Registered.requirements model)) : es = fs := by
  obtain ⟨l,s,t,entry,run,pub⟩ := one.run
  obtain ⟨l',s',t',entry',run',pub'⟩ := two.run
  exact verified.publicControlAndAddresses l l' s s' es fs t t' entry entry' run run' (pub.trans pub'.symm)

theorem heapFacts {model : Model p} (verified : Equal (HeapFree.Registered.requirements model))
    {s : model.Initial} (start : model.entry l s) :
    ∃ es t, model.run l s es t ∧
      model.after t = HeapFree.Registered.outputBytes (model.before s) (model.buffers l s) (model.heap l s) ∧
      model.returned l s t ∧ es.length ≤ 2400 ∧
      ∀ e ∈ es, HeapFree.Registered.permitted (model.buffers l s) model.image.length model.stackBytes e := by
  obtain ⟨es,t,run⟩ := verified.terminationAndBounds.1 l s start
  exact ⟨es,t,run,verified.referenceOutput l s es t start run,verified.callingConvention.2 l s es t start run,
    verified.terminationAndBounds.2 l s es t start run,verified.memoryBounds.2 l s es t start run⟩

end Quic.StreamTell.Registered
