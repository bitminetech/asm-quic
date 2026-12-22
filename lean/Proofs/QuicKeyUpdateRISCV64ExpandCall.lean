import Proofs.QuicKeyUpdateRISCV64Prepared
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights} {i : Nat} {ra : Nat} {d : Side}

structure ReadyExpand (p : Placement) (base : Address) (s t : RAMMachine) (d : Side) (ra : Nat) : Prop
    extends Prepared p base s t ra where
  pc : t.regs.get? .PC = some (expandPC base)
  args : Quic.ExpandLabel.RISCV64.pointers t = KeyUpdate.expand (pointers base s) d

theorem ReadyExpand.entry (r : ReadyExpand p base s t d ra) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) t perm := by
  have h := g.expand t r.available d r.args
  have al : (expandPC base).toNat % 4 = 0 := by
    have := e.aligned
    simp [expandPC,BitVec.toNat_sub]
    omega
  refine ⟨r.pc,al,h.extent,h.before,h.loaded,h.code,r.init,by rw [r.spEq];exact r.sp,
    ?_,?_,?_,?_,?_,?_,?_,r.spAligned e,r.room e (by decide),r.ret e,?_,
    h.unique,h.contiguous,h.controls,h.fetchRAM,h.readProfile,
    h.reads,h.stores,h.shaAlign,h.shaEnd,h.shaLoaded,
    h.shaSep,h.routines,h.lease,h.stackRead,h.stackWrite,
    h.outputWrite,h.imageRead,h.textExecute,h.imageReadOnly⟩
  · obtain ⟨v,z⟩ := r.init .x10 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x11 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x12 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x13 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x14 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x15 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x16 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,r.args]
    have c := smaller e (n:=1520) (by decide)
    apply e.inputs.forExpand c d
    have := e.lower
    have := stackNat e
    have ln : (stack s-1520).toNat = (stackPointer s).toNat-160-1520 := lowNat e (n:=1520) (by decide)
    have tn : (tmp s).toNat = (stack s).toNat+112 := by
      rw [tmp,offset,offset_nat _ _ (by omega)]
    change Quic.ExpandLabel.Span (stack s-1520) 1520 (tmp s) 32
    refine ⟨by omega,?_⟩
    unfold within
    intros
    omega

def expandArea (p : Placement) (s : RAMMachine) (i : Nat) :=
  extra p s i ∨ owns p (tmp s) 32 i

theorem expandScope (h : expandArea p s i) : writes p s i := by
  rcases h with h|⟨j,hj,eq⟩
  · exact .inr h
  · rw [tmp,addOffset] at eq
    exact .inl ⟨112+j,by omega,eq⟩

theorem ReadyExpand.writes (r : ReadyExpand p base s t d ra) :
    Quic.ExpandLabel.RISCV64.writes p t i → expandArea p s i := by
  unfold Quic.ExpandLabel.RISCV64.writes Quic.ExpandLabel.RISCV64.bottom
  rw [r.spEq,r.args]
  rintro (w|w)
  · left
    refine narrowStack (n:=304) (by decide) ?_ w
    simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · exact .inr w

def AfterExpand (p : Placement) (base : Address) (s t u : RAMMachine) (d : Side) (ra : Nat) :=
  Resident p base s u ∧ At p base s u ra ∧
    Quic.ExpandLabel.Post (stack s-1520) 1520 (KeyUpdate.expand (pointers base s) d) (view p t).byteAt (view p u).byteAt ∧
    (∀ j < 13, savedGpr u j = savedGpr t j)

theorem ReadyExpand.finish (r : ReadyExpand p base s t d ra) (e : Entry p base s perm) {log}
    (run : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t u perm log) (init : Native.Initialized u) :
    AfterExpand p base s t u d ra := by
  obtain ⟨_,_,_,_,_,_,⟨pc,sp,regs,ret,frame,post⟩,_⟩ := run
  have recent : Frame t u (expandArea p s) := frame_weaken frame (fun _ => r.writes)
  have pos : At p base s u ra :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent (fun _ w => expandScope w))⟩
  rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,r.args] at post
  have stable := (staged e.inputs (smaller e (n:=1520) (by decide)) d
    (r.effect.constants e.inputs e.labels) post).2
  have slots : Slots p s u 13 := by
    intro j hj
    refine Eq.trans ?_ (r.slots j hj)
    apply mapped_agrees
    intro k hk
    rw [slot,addOffset]
    apply unchanged recent p
    rintro (h|h)
    · exact e.expandSep _ (by omega) h
    · exact e.tmpSep _ (by omega) h
  exact ⟨⟨sp.trans r.sp,(regs 2 (by decide)).trans r.owner,init,slots,pos.frame,
    r.effect.trans (stable.framed _)⟩,pos,post,regs⟩

theorem expandPair (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadyExpand p base s t d ra) (q : ReadyExpand p base x y d ra) :
    ∃ log u v, Update p base t u perm log ∧ Update p base y v rights log ∧
      AfterExpand p base s t u d ra ∧ AfterExpand p base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have same : Quic.ExpandLabel.RISCV64.Public p t y :=
    ⟨sp,by rw [r.args,q.args,samePointers pub],ret⟩
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.ExpandLabel.RISCV64.equalInitialized p (expandPC base) t y perm rights l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.KeyUpdate.RISCV64
