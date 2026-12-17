import Proofs.QuicOnOpenStreamRISCV64ActionData

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

open Quic.Action.Registered (expectedReads expectedWrites expectedReads_fit expectedWrites_fit)
open Quic.Action.RISCV64 (aligned)

theorem notice_frame (k : ActionReady a s) (h : ResidentFrame (appendFootprint a) s t) :
    CallFrame a t := by
  have f := k.held.frame.1
  exact ⟨fun j hj => (f.regs j hj).trans (h.1 j fun bad => hj (.inl (.inl bad))),
    fun i hi => (f.ram i hi).trans (h.2 i (.inl hi)), fun i hi => h.retains i (f.retains i hi)⟩

theorem notice_read (e : Loaded load a) (v : Address) (w : Nat)
    (hit : (v,w) ∈ expectedReads .linuxRV (actionKey .linuxRV a.b a.x)) :
    canRead a.b v w ∧
    (v ≠ Action.Registered.address a.b.actions 16 →
      ∀ j < w, appendFootprint a (a.physical (Action.Registered.address v j)).toNat) := by
  have g := e.geometry
  have geo := g.actionGeo e.input.valid e.input.capacity
  have fit := expectedReads_fit geo _ hit
  have arg : (Region.mk (a.b.appendArg .linuxRV) 16).Valid := geo.inputValid
  have list : (Region.mk a.b.actions 8).Valid := by
    have ok := e.input.valid.used
    have ext := e.input.capacity
    have size : a.b.actions.toNat + a.b.capacity ≤ 2^64 := g.actions
    change a.b.actions.toNat + 8 ≤ 2^64
    omega
  have read (alg : v.toNat % 8 = 0) (sz : w = 8) : canRead a.b v w := by
    refine ⟨.inr sz,by rw [sz];exact alg,?_⟩
    rcases fit with ram|input|stack
    · exact .inr (.inr (.inl ram))
    · exact .inr (.inr (.inr (Geometry.inStack (subinside g.arg.1 input))))
    · exact .inr (.inr (.inr (Geometry.inStack (subinside g.nested stack))))
  have protect {base : Address} (ok : inside ⟨a.b.appendArg .linuxRV,16⟩ base 8) :
      ∀ j < 8, appendFootprint a (a.physical (Action.Registered.address base j)).toNat :=
    fun j hj => .inr ⟨_,rfl,.inl (offset_in arg ok hj)⟩
  simp only [expectedReads,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with (fixed|maybe)|stack
  · rcases fixed with eq|eq|eq <;> cases eq
    · exact ⟨read (aligned g.actionAlign 16 (by decide)) rfl,fun no => (no rfl).elim⟩
    · exact ⟨read g.actionAlign rfl,fun _ j hj => .inr ⟨_,rfl,
        .inr (offset_in list (a := a.b.actions) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj)⟩⟩
    · exact ⟨read (aligned g.arg.2.2 8 (by decide)) rfl,
        fun _ => protect (inside_offset arg (d := 8) (Nat.le_refl 16) (by decide))⟩
  · split at maybe
    · cases List.mem_singleton.mp maybe
      exact ⟨read g.arg.2.2 rfl,fun _ => protect ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩⟩
    · contradiction
  · simp [Quic.Put24.Contract.Profile.stack] at stack

theorem notice_write (e : Loaded load a) {v : Address}
    (hit : (v,8) ∈ expectedWrites (actionKey .linuxRV a.b a.x)) :
    canWrite a.b v 8 ∧ ∀ j < 8,
      ¬ appendFootprint a (a.physical (Action.Registered.address v j)).toNat := by
  have g := e.geometry
  have geo := g.actionGeo e.input.valid e.input.capacity
  have fit := expectedWrites_fit geo _ hit
  have isWord : v.toNat % 8 = 0 ∧
      (v = a.b.output .linuxRV ∨ a.b.actions.toNat + 16 ≤ v.toNat) := by
    unfold expectedWrites at hit
    split at hit
    · rename_i enough
      simp only [List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hit
      have size : a.b.actions.toNat + a.b.capacity ≤ 2^64 := g.actions
      have count : a.x.count % 8 = 0 := e.input.valid.notify.2.1
      change 24 + a.x.count + 40 ≤ a.b.capacity at enough
      rcases hit with ⟨j,hj,eq⟩|eq|eq
      · cases eq
        change j < 40 / 8 at hj
        refine ⟨aligned g.actionAlign _ ?_,.inr ?_⟩
        · change (24+a.x.count+8*j)%8 = 0;omega
        · change _ ≤ (Action.Registered.address a.b.actions (24+a.x.count+8*j)).toNat
          rw [Action.Registered.addressNat (by omega)];omega
      · cases eq
        exact ⟨aligned g.actionAlign 16 (by decide),.inr (by
          change _ ≤ (Action.Registered.address a.b.actions 16).toNat
          rw [Action.Registered.addressNat (by omega)];omega)⟩
      · cases eq;exact ⟨g.output.2.2,.inl rfl⟩
    · contradiction
  have can : canWrite a.b v 8 := by
    refine ⟨.inr rfl,isWord.1,?_⟩
    exact fit.elim (fun list => .inr (.inl list)) (fun out => .inr (.inr (subinside g.output.1 out)))
  refine ⟨can,?_⟩
  intro j hj h
  rcases h with bad|⟨q,eq,bad⟩
  · exact e.writesApart _ _ can j hj bad
  have alias := e.writeInjective v q 8 can j hj (BitVec.eq_of_toNat_eq eq)
  subst q
  rcases fit with list|out
  · have mem := offset_in g.actions (a := v) (w := 8) list hj
    rcases bad with arg|head
    · exact geo.listInput _ mem arg
    · have pos := offset_nat (r := ⟨v,8⟩) (subvalid g.actions list) (d := j) (w := 1) hj (by decide)
      have large := isWord.2.resolve_left (fun eq => by
        subst v
        exact geo.listResult _ mem (offset_in geo.resultValid (w := 8) (a := a.b.output .linuxRV)
          ⟨Nat.le_refl _,Nat.le_refl _⟩ hj))
      have hi : (v + BitVec.ofNat 64 j).toNat < a.b.actions.toNat + 8 := head.2
      change (v + BitVec.ofNat 64 j).toNat = v.toNat + j at pos
      omega
  · have mem := offset_in geo.resultValid (a := v) (w := 8) out hj
    rcases bad with arg|head
    · exact geo.resultInput _ mem arg
    · apply geo.listResult _ _ mem
      have used := e.input.valid.used
      have cap := e.input.capacity
      exact submem (r := a.b.list) (v := a.b.actions) (n := 8)
        ⟨Nat.le_refl _,Nat.add_le_add_left (by change 8 ≤ a.b.capacity;omega) _⟩ head

theorem action_entry (e : Loaded load a) (k : ActionReady a s) :
    Quic.Action.RISCV64.Entry a.calls.action (actionInput a s) := by
  have id := e.link.identities.2.2.2.2
  have g := e.geometry
  have geo := g.actionGeo e.input.valid e.input.capacity
  have data := action_values e k
  have f := k.held.frame
  have key := action_key e k
  have ret := actionPC e
  have base := action_base e
  have live := e.live s f.1.platform
  obtain ⟨bits,mode,bitsOK,bit,modeOK⟩ := e.translation s f.1.platform.regs
  refine ⟨id,by rw [key];exact geo,?_,?_,?_,?_,?_,?_,trivial,?_,?_,live.1,
    live.2.1,live.2.2.1,⟨bits,bitsOK,bit⟩,live.2.2.2.1,⟨mode,modeOK⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [base];exact k.pc
  · rw [ret];exact k.link
  · intro r hr
    have sp : s.regs.get? .x2 = some (frameBase a.b) := k.held.sp
    have act : s.regs.get? .x10 = some a.b.actions := k.actions
    have arg : s.regs.get? .x11 = some (a.b.appendArg .linuxRV) := k.request
    have dst : s.regs.get? .x12 = some (a.b.output .linuxRV) := k.output
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp [actionInput,sp,act,arg,dst]
  · rw [base];exact action_aligned e
  · rw [key];exact g.child_aligned
  · rw [ret]
    have h := e.alignment
    rw [← e.located.entry] at h
    rw [BitVec.toNat_add,show (112 : Address).toNat = 112 by rfl];omega
  · rw [key];exact data.capacity
  · rw [key];exact data.offset
  · rw [base]
    exact fun u hu => e.actionFetch u (notice_frame k hu).platform
  · rw [key]
    intro u hu v n hit
    have grant := e.reads u (notice_frame k hu).platform v n (notice_read e v n hit).1
    exact ⟨⟨a.physical v,grant.1,grant.2.1⟩,grant.2.2.1⟩
  · rw [key]
    exact fun u hu v hit => e.words u (notice_frame k hu).platform v (notice_write e hit).1
  · rw [base]
    intro i hi
    let r : Region := ⟨a.b.action,(actionImage .linuxRV).length⟩
    have hit : r ∈ a.b.images .linuxRV := by simp [Buffers.images,r]
    exact .inl (e.protectedCode _ (.inl ⟨r,hit,Action.Registered.addressIn (g.executable hit) hi⟩))
  · rw [key]
    exact fun v w hit => (notice_read e v w hit).2
  · rw [key]
    intro v hit j hj
    have grant := notice_write e hit
    have eq := e.writeLinear v 8 grant.1 j hj
    exact ⟨eq,by rw [← show (actionInput a s).physical (Action.Registered.address v j) =
      Action.Registered.address ((actionInput a s).physical v) j from eq];exact grant.2 j hj⟩
  · rw [key]
    intro v hit q outside j hj eq
    have can := (notice_write e hit).1
    have alias := e.writeInjective v q 8 can j hj ((e.writeLinear _ _ can j hj).trans eq.symm)
    subst q
    apply outside
    have fit := expectedWrites_fit geo _ hit
    have valid : (Region.mk v 8).Valid := fit.elim (subvalid geo.listValid) (subvalid geo.resultValid)
    exact offset_in valid (w := 8) (a := v) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj

end Quic.OnOpenStream.RISCV64
