import Proofs.QuicConnTellRISCV64ActionReady
import Proofs.QuicActionGeometry

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 8000000


variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

open Quic.Action.Registered (expectedReads expectedWrites expectedReads_fit expectedWrites_fit)
open Quic.Action.RISCV64 (aligned)

variable {i : Fin 3} {count n : Nat}
abbrev actionFoot (a : Invocation) := appendFootprint a (cell .linuxRV a.b (actionArg .linuxRV))

theorem AtAction.platform (k : AtAction a s i) (h : ResidentFrame (actionInput a s).footprint s t) :
    PlatformFrame a t := by
  have f := k.frame
  exact ⟨fun j hj => (f.regs j hj).trans (h.1 j fun bad => hj (.inl (.inl bad))),
    fun j hj => (f.ram j hj).trans (h.2 j (.inl hj)),fun j hj => h.retains j (f.retains j hj)⟩

theorem AtAction.foot (k : AtAction a s i) : (actionInput a s).footprint = actionFoot a := by
  simp only [actionFoot,actionInput,Action.RISCV64.reg,k.request,Option.getD_some]

theorem notice_read (e : Loaded load a)
    (geo : Action.Registered.Geometry .linuxRV Action.RISCV64.image
      (actionKey .linuxRV a.b a.calls i count n)) (v : Address) (w : Nat)
    (hit : (v,w) ∈ expectedReads .linuxRV (actionKey .linuxRV a.b a.calls i count n)) :
    canRead a.b v w ∧
    (v ≠ Action.Registered.address a.b.actions 16 →
      ∀ j < w, actionFoot a (a.physical (Action.Registered.address v j)).toNat) := by
  have g := e.geometry
  have fit := expectedReads_fit geo _ hit
  have arg : (Region.mk (cell .linuxRV a.b (actionArg .linuxRV)) 16).Valid := geo.inputValid
  have list : (Region.mk a.b.actions 8).Valid := by
    have ok := g.header
    have size : a.b.actions.toNat + a.b.capacity ≤ 2^64 := g.list
    change a.b.actions.toNat + 8 ≤ 2^64
    omega
  have read (alg : v.toNat % 8 = 0) (sz : w = 8) : canRead a.b v w := by
    refine ⟨.inr (.inr (.inr sz)),by rw [sz];exact alg,?_⟩
    rcases fit with ram|input|stack
    · exact .inr (.inr (.inr (.inl ram)))
    · exact .inr (.inr (.inr (.inr (subinside (g.frameRead (argFits _) (by decide)) input))))
    · exact .inr (.inr (.inr (.inr (subinside g.childStack stack))))
  have protect {base : Address} (ok : inside ⟨cell .linuxRV a.b (actionArg .linuxRV),16⟩ base 8) :
      ∀ j < 8, actionFoot a (a.physical (Action.Registered.address base j)).toNat :=
    fun j hj => .inr ⟨_,rfl,.inl (offset_in arg ok hj)⟩
  simp only [expectedReads,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with (fixed|maybe)|stack
  · rcases fixed with eq|eq|eq <;> cases eq
    · exact ⟨read (aligned geo.listAligned 16 (by decide)) rfl,fun no => (no rfl).elim⟩
    · exact ⟨read geo.listAligned rfl,fun _ j hj => .inr ⟨_,rfl,
        .inr (offset_in list (a := a.b.actions) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj)⟩⟩
    · exact ⟨read (aligned geo.inputAligned 8 (by decide)) rfl,
        fun _ => protect (inside_offset arg (d := 8) (Nat.le_refl 16) (by decide))⟩
  · split at maybe
    · cases List.mem_singleton.mp maybe
      exact ⟨read geo.inputAligned rfl,fun _ => protect ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩⟩
    · contradiction
  · simp [Quic.Put24.Contract.Profile.stack] at stack

theorem notice_write (e : Loaded load a)
    (geo : Action.Registered.Geometry .linuxRV Action.RISCV64.image
      (actionKey .linuxRV a.b a.calls i count n)) {v : Address}
    (hit : (v,8) ∈ expectedWrites (actionKey .linuxRV a.b a.calls i count n)) :
    canWrite a.b v 8 ∧ ∀ j < 8,
      ¬ actionFoot a (a.physical (Action.Registered.address v j)).toNat := by
  have g := e.geometry
  have fit := expectedWrites_fit geo _ hit
  have isWord : v.toNat % 8 = 0 ∧
      (v = cell .linuxRV a.b (actionOut .linuxRV) ∨ a.b.actions.toNat + 16 ≤ v.toNat) := by
    unfold expectedWrites at hit
    split at hit
    · rename_i enough
      simp only [List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hit
      have size : a.b.actions.toNat + a.b.capacity ≤ 2^64 := g.list
      have mult : count % 8 = 0 := geo.admitted.2.1
      change 24 + count + n ≤ a.b.capacity at enough
      rcases hit with ⟨j,hj,eq⟩|eq|eq
      · cases eq
        change j < n / 8 at hj
        refine ⟨aligned geo.listAligned _ ?_,.inr ?_⟩
        · change (24+count+8*j)%8 = 0;omega
        · change _ ≤ (Action.Registered.address a.b.actions (24+count+8*j)).toNat
          rw [Action.Registered.addressNat (by omega)];omega
      · cases eq
        exact ⟨aligned geo.listAligned 16 (by decide),.inr (by
          change _ ≤ (Action.Registered.address a.b.actions 16).toNat
          rw [Action.Registered.addressNat (by omega)];omega)⟩
      · cases eq;exact ⟨geo.resultAligned,.inl rfl⟩
    · contradiction
  have can : canWrite a.b v 8 := by
    refine ⟨by decide,isWord.1,?_⟩
    exact fit.elim (fun list => .inr (.inl list)) (fun out => .inr (.inr (subinside (g.frameWord (outFits _) (by decide)) out)))
  refine ⟨can,?_⟩
  intro j hj h
  rcases h with bad|⟨q,eq,bad⟩
  · exact e.writesApart _ _ can j hj bad
  have alias := e.writeInjective v q 8 can j hj (BitVec.eq_of_toNat_eq eq)
  subst q
  rcases fit with list|out
  · have mem := offset_in g.list (a := v) (w := 8) list hj
    rcases bad with arg|head
    · exact geo.listInput _ mem arg
    · have pos := offset_nat (r := ⟨v,8⟩) (subvalid g.list list) (d := j) (w := 1) hj (by decide)
      have large := isWord.2.resolve_left (fun eq => by
        subst v
        exact geo.listResult _ mem (offset_in geo.resultValid (w := 8) (a := cell .linuxRV a.b (actionOut .linuxRV))
          ⟨Nat.le_refl _,Nat.le_refl _⟩ hj))
      have hi : (v + BitVec.ofNat 64 j).toNat < a.b.actions.toNat + 8 := head.2
      change (v + BitVec.ofNat 64 j).toNat = v.toNat + j at pos
      omega
  · have mem := offset_in geo.resultValid (a := v) (w := 8) out hj
    rcases bad with arg|head
    · exact geo.resultInput _ mem arg
    · apply geo.listResult _ _ mem
      have cap := g.header
      exact submem (r := a.b.list) (v := a.b.actions) (n := 8)
        ⟨Nat.le_refl _,Nat.add_le_add_left (by change 8 ≤ a.b.capacity;omega) _⟩ head

end Quic.ConnTell.RISCV64
