import Proofs.QuicNextRxKeysARM64Resident
import Expected.QuicKeyUpdateARM64Outcome
import Proofs.QuicAppKeysARM64Secret
import Proofs.QuicAppKeysARM64Install
import Proofs.QuicKeyUpdateARM64Restore
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}


structure Resident (base : Address) (s t : State) : Prop where
  sp : t.sp = inner s
  live : t.status = .Running
  owner : reg t 19 = reg s 19
  keep : Retained s.mem t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, clear s a → t.mem.cells a = s.mem.cells a

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1824 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1824 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega

theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    HasImage base t.mem :=
  keptImage e (fun a h g => r.cells a ⟨h,g⟩)


open Quic.NextRxKeys.ARM64 (wordRead)

theorem Resident.available (r : Resident base s t) : Available s t :=
  ⟨r.keep.perm,r.cells,r.sp,r.live,r.owner⟩

theorem scopeEq (base : Address) (s : State) :
    writable (pointers 0 s) = writable (pointers base s) := by
  funext a
  simp only [writable,pointers]

theorem Resident.frame (r : Resident base s t) (e : Entry base s) :
    Framed (bottom s) 1824 (pointers base s) s.mem.read8 t.mem.read8 := by
  intro x f w
  have c : clear s x := ⟨(off e).mpr f, by rw [scopeEq base];exact w⟩
  simp only [Memory.read8,r.cells x c]

theorem Resident.roleEq (r : Resident base s t) (e : Entry base s) :
    t.mem.read64 (reg t 19+16) = s.mem.read64 (reg s 19+16) := by
  rw [r.owner,wordRead,wordRead]
  exact (r.frame e).roleEq e.inputs

theorem Resident.allowed (r : Resident base s t) (e : Entry base s) :
    t.mem.read64 (reg t 19+16) = 0 ∨ t.mem.read64 (reg t 19+16) = 1 := by
  rw [r.roleEq e,wordRead]
  exact e.allowed

theorem Resident.move (r : Resident base s t) (mem : u.mem = t.mem) (sp : u.sp = t.sp)
    (live : u.status = t.status) (owner : reg u 19 = reg t 19) :
    Resident base s u := by
  refine ⟨sp.trans r.sp,live.trans r.live,owner.trans r.owner,?_,?_,?_⟩
  all_goals rw [mem]
  · exact r.keep
  · exact r.slots
  · exact r.cells

def above (s : State) (a : Address) := a.toNat < s.sp.toNat - 1824 ∨ s.sp.toNat - 112 ≤ a.toNat

theorem disjoint (e : Entry base s) {a : Address} (w : writable (pointers base s) a) : free s a := by
  let g := e.inputs
  apply (off e).mpr
  rcases w with h|h|h
  · exact (g.span (i:=1608) (k:=96) (by decide) (by decide)).apart _ h
  · exact (g.span (i:=1832) (k:=176) (by decide) (by decide)).apart _ h
  · exact (g.span (i:=2016) (k:=8) (by decide) (by decide)).apart _ h

theorem Resident.advance (r : Resident base s t) (e : Entry base s)
    (sp : u.sp = t.sp) (live : u.status = .Running)
    (regs : ∀ i : Fin 11, reg u (BitVec.ofNat 5 (19+i.val)) = reg t (BitVec.ofNat 5 (19+i.val)))
    (keep : Retained t.mem u.mem)
    (stable : ∀ a, above s a → ¬writable (pointers base s) a → u.mem.cells a = t.mem.cells a) :
    Resident base s u := by
  have owner : reg u 19 = reg t 19 := regs 0
  refine ⟨sp.trans r.sp,live,owner.trans r.owner,r.keep.trans keep,?_,?_⟩
  · intro i hi
    refine (stable _ ?_ (fun w => slotBusy e (by omega) (disjoint e w))).trans (r.slots i hi)
    exact .inr (by rw [slotNat e (by omega)];omega)
  · rintro a ⟨f,w⟩
    exact (stable _ (by unfold above;unfold free at f;omega) (by rw [scopeEq base] at w;exact w)).trans (r.cells a ⟨f,w⟩)

theorem innerNat (e : Entry base s) : (inner s).toNat = s.sp.toNat-144 :=
  Quic.ExpandLabel.ARM64.minusNat s.sp 144 (by have := e.room;omega)

theorem smaller (e : Entry base s) {n : Nat} (h : n ≤ 1680) :
    Covers (bottom s) 1824 (inner s - BitVec.ofNat 64 n) n := by
  have := e.room
  have pos := innerNat e
  have eq := Quic.ExpandLabel.ARM64.minusNat (inner s) n (by omega)
  unfold Covers within
  rw [bottomNat e]
  intros
  omega

def saved (base : Address) (s : State) := op7 (saving base s 6)

theorem initial (e : Entry base s) :
    Path base s (prefixLog base s.sp ++ [⟨base+28,4,[]⟩]) (saved base s) ∧
    Resident base s (saved base s) ∧ Outside (bottom s) 1824 s.mem.read8 (saved base s).mem.read8 := by
  have h := one (k:=7) (s:=saving base s 6) (saveImage e 6 (by decide)) (by decide)
    rfl e.live dec7 (op7_eq _ _)
  have keep : ∀ a, free s a → (saved base s).mem.cells a = s.mem.cells a := by
    intro a f
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e (by omega) f
  refine ⟨(prefixPath e).trans h,⟨?_,e.live,rfl,(prefixPath e).keeps,fun _ _ => rfl,
    fun a w => keep a w.1⟩,?_⟩
  · change s.sp-112-32 = s.sp-144
    rw [BitVec.sub_sub];rfl
  · intro a f
    simp only [Memory.read8,keep a ((off e).mpr f)]

end Quic.KeyUpdate.ARM64
