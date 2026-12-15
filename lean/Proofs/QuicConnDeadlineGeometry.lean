import Proofs.QuicConnDeadlineBaseline
import Proofs.QuicLookupBounds

namespace Quic.ConnDeadline
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.HeapAlloc.Registered (inside)
open Quic.Slot.Registered (Obs)
variable {p : Profile} {d : Data p}
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem nestedCall (d : Data p) (j : Fin 8) :
    (d.ch j).actualCall = d.branch p j := by
  rw [(d.ch j).callIdentity,d.nested,d.slide]
  unfold Args.branch
  rw [← d.pc,d.l.entryIdentity,d.origin]
  unfold Linked.childPC atByte
  rw [BitVec.add_assoc,BitVec.add_comm _ d.l.slide,← BitVec.add_assoc]

def window (p : Profile) (j : Fin 8) :=
  (Linked.site p j).call ++ (Linked.site p j).continuation

theorem windows (p : Profile) : ∀ j : Fin 8,
    (Linked.branch p j).off + (window p j).length ≤ (Linked.image p).length ∧
    ((Linked.image p).drop (Linked.branch p j).off).take (window p j).length = window p j := by
  cases p <;> decide +kernel

theorem portion {r : Region} (hv : r.Valid) {i n : Nat} (fit : i+n ≤ r.size)
    (pos : 0 < n := by decide) : Within ⟨atByte r.base i,n⟩ r := by
  unfold Within Region.Valid at *
  simp only
  rw [disp (by omega)]
  omega

theorem aligned {r : Region} (hv : r.Valid) (ha : r.base.toNat % 8 = 0)
    {i : Nat} (fit : i+8 ≤ r.size) (ai : i % 8 = 0) :
    (atByte r.base i).toNat % 8 = 0 := by
  unfold Region.Valid at hv
  rw [disp (by omega)]
  omega

theorem traceLength (a : Args) (p : Profile) (j : Fin 8) (time prior : Address) :
    (a.events p j time prior).length ≤ 7 := by
  unfold Args.events WakeAt.Registered.trace
  cases p <;> simp only <;> split <;> simp

namespace Loans
variable (h : Loans d)
include h

theorem stackOk : d.stack.Valid := Nat.le_of_lt h.stack
theorem frameIn : Within d.frame d.stack := by
  have ht := h.stack
  simp only [Data.frame,Data.stack,Within,Region.Valid] at *
  omega

theorem noText {r : Region} (mem : r ∈ d.texts) {x} (hit : r.Contains x) :
    ¬ d.writable x := by
  have text := h.text r mem
  rintro (f | w)
  · exact text.2.1 _ (h.frameIn.sub f) hit
  · exact text.2.2.1 _ w hit

theorem loaded {m n : Address → BitVec 8} (resident : Loaded d m)
    (unchanged : ∀ a, ¬ d.writable a → n a = m a) : Loaded d n := by
  have same {r : Region} (mem : r ∈ d.texts) {bs : List UInt8}
      (size : bs.length = r.size) (bytes : Holds m r.base bs) : Holds n r.base bs := by
    intro i hi
    rw [unchanged _ (h.noText mem (member (h.text r mem).1 (size ▸ hi)))]
    exact bytes i hi
  exact ⟨same (r := d.incoming) (by simp [Data.texts]) rfl resident.setup,
    same (r := d.code) (by simp [Data.texts]) rfl resident.body,
    same (r := d.child) (by simp [Data.texts]) (by cases p <;> rfl) resident.wake⟩

theorem immutable {r : Region} (mem : r ∈ [d.connection,d.header]) {a : Address}
    (fit : Within ⟨a,8⟩ r) (i : Nat) (hi : i < 8) : ¬ d.writable (atByte a i) := by
  have x := fit.sub (member fit.1 hi)
  have v : r ∈ d.inputs := by simp only [Data.inputs,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢; exact mem.imp_right Or.inl
  rintro (f | w)
  · have y := h.frameIn.sub f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact h.inputs.1 _ y x
    · exact h.inputs.2 _ y x
  · exact h.output r v _ w x

theorem tracePC (j : Fin 8) (time prior : Word) :
    ∀ e ∈ d.events p j time prior, d.child.Contains e.1 := by
  have valid := (h.text d.child (by simp [Data.texts])).1
  have fit (i : Nat) (hi : i < WakeAt.Registered.fetchExtent p) :
      d.child.Contains (atByte d.target i) := member valid hi
  cases p <;>
    simp only [Args.events,WakeAt.Registered.trace,Args.key] <;>
    split <;> simp only [List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;>
    repeat' first
      | exact fit 0 (by decide)
      | exact fit 2 (by decide)
      | exact fit 3 (by decide)
      | exact fit 4 (by decide)
      | exact fit 6 (by decide)
      | exact fit 8 (by decide)
      | exact fit 10 (by decide)
      | exact fit 11 (by decide)
      | exact fit 12 (by decide)
      | exact fit 13 (by decide)
      | exact fit 16 (by decide)
      | exact fit 20 (by decide)
      | exact fit 24 (by decide)
      | apply And.intro

theorem candidate (j : Fin 8) :
    let a := d.candidate p j
    (a.toNat % 8 = 0) ∧ (Region.mk a 8).Valid ∧ d.readable a 8 ∧
      d.output.Disjoint ⟨a,8⟩ := by
  have fit (r : Region) (mem : r ∈ d.inputs) (vr : r.Valid)
      (ha : r.base.toNat % 8 = 0) (i : Nat) (hi : i+8 ≤ r.size) (ai : i%8 = 0) :
      let a := atByte r.base i
      (a.toNat % 8 = 0) ∧ (Region.mk a 8).Valid ∧ d.readable a 8 ∧ d.output.Disjoint ⟨a,8⟩ := by
    have sub := portion vr hi
    refine ⟨aligned vr ha hi ai,sub.1,?_,fun x w hit => h.output r mem x w (sub.sub hit)⟩
    simp only [Data.inputs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl sub.2
    · exact .inr (.inl sub.2)
    · exact .inr (.inr sub.2)
  have a := fit d.connection (by simp [Data.inputs]) h.conn h.alignment.1
  have b := fit d.header (by simp [Data.inputs]) h.node h.alignment.2.1
  have st := h.base
  have ha : d.stack.base.toNat % 8 = 0 := by
    change d.base.toNat % 8 = 0
    have : p.stack = 0 ∨ p.stack = 8 := by cases p <;> decide
    omega
  have c := fit d.stack (by simp [Data.inputs]) h.stackOk ha
  match j with
  | ⟨0,_⟩ => exact b 208 (by simp [Data.header]) (by decide)
  | ⟨1,_⟩ => exact a 2304 (by simp [Data.connection]) (by decide)
  | ⟨2,_⟩ => exact a 2312 (by simp [Data.connection]) (by decide)
  | ⟨3,_⟩ => exact a 2336 (by simp [Data.connection]) (by decide)
  | ⟨4,_⟩ => exact a 2344 (by simp [Data.connection]) (by decide)
  | ⟨5,_⟩ => exact a 2008 (by simp [Data.connection]) (by decide)
  | ⟨6,_⟩ => exact a 1384 (by simp [Data.connection]) (by decide)
  | ⟨7,_⟩ => exact c (tempOffset p) (by change tempOffset p + 8 ≤ frameSize p + p.stack; cases p <;> decide) (by cases p <;> decide)

theorem edge (j : Fin 8) :
    Within ⟨(d.ch j).actualCall,(window p j).length⟩ d.code := by
  rw [nestedCall]
  exact portion (h.text d.code (by simp [Data.texts])).1 (windows p j).1
    (by revert j; cases p <;> decide +kernel)

theorem linked (j : Fin 8) {m : Address → BitVec 8} (loaded : Loaded d m)
    (exec : Address → Nat → Prop)
    (allow : exec (d.ch j).actualCall (window p j).length) :
    WakeAt.Registered.LinkedCall p (d.ch j) m exec d.wake := by
  obtain ⟨_,mem,pc⟩ := (Linked.registered p).2 j
  refine ⟨d.callee j,Linked.site p j,mem,(d.nested j).trans pc,
    (h.edge j).1,allow,?_,?_⟩
  · exact fun x out hit => (h.text d.code (by simp [Data.texts])).2.2.1 x out ((h.edge j).sub hit)
  · intro i hi
    change i < (window p j).length at hi
    have len := (windows p j).1
    have eq := (windows p j).2
    have hit : (Linked.branch p j).off+i < (Linked.image p).length := by omega
    have e := congrArg (fun bs : List UInt8 => bs[i]?) eq
    simp only [List.getElem?_take,List.getElem?_drop,if_pos hi,List.getElem?_eq_getElem hit,
      List.getElem?_eq_getElem hi,Option.some.injEq] at e
    rw [nestedCall]
    unfold Args.branch atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (loaded.body _ hit).trans (congrArg UInt8.toBitVec e)

end Loans
end Quic.ConnDeadline
