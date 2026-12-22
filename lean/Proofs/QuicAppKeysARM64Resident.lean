import Expected.QuicAppKeysARM64Outcome
import Proofs.QuicAppKeysARM64Secret
import Proofs.QuicAppKeysARM64Next
import Proofs.QuicAppKeysARM64Install
import Proofs.QuicAppKeysARM64Restore
namespace Quic.AppKeys.ARM64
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
  sp : t.sp = stack s
  live : t.status = .Running
  owner : reg t 19 = reg s 19
  block : tls t = tls s
  keep : Retained s.mem t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, clear s a → t.mem.cells a = s.mem.cells a

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1776 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1776 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega

theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    HasImage base t.mem :=
  keptImage e (fun a h g => r.cells a ⟨h,g⟩)


open Quic.NextRxKeys.ARM64 (wordRead)

theorem Resident.available (r : Resident base s t) : Available s t :=
  ⟨r.keep.perm,r.cells,r.sp,r.live,r.owner,r.block⟩

theorem scopeEq (base : Address) (s : State) :
    writable (pointers 0 s) = writable (pointers base s) := by
  funext a
  simp only [writable,installed,touches,Quic.InstallKeys.writable,Quic.InstallKeys.record,
    Quic.InstallKeys.space,Quic.InstallKeys.output,pair,buffer,pointers]
  rfl

theorem Resident.frame (r : Resident base s t) (e : Entry base s) :
    Outside (bottom s) 1776 (writable (pointers base s)) s.mem.read8 t.mem.read8 := by
  intro x f w
  have c : clear s x := ⟨(off e).mpr f, by rw [scopeEq base];exact w⟩
  simp only [Memory.read8,r.cells x c]

theorem Resident.countEq (r : Resident base s t) (e : Entry base s) : count t = count s := by
  unfold count
  rw [r.block,wordRead,wordRead]
  apply congrArg BitVec.toNat
  apply Quic.InstallKeys.wordSame
  intro i hi
  apply (r.frame e).tls e.inputs
  all_goals
    change _ < 8 at hi
    have loc : (atByte (tls s+704+16) i).toNat = (tls s).toNat + (720+i) := by
      rw [BitVec.add_assoc]
      change (atByte (atByte (tls s) 720) i).toNat = _
      rw [Quic.HkdfExtract.plus]
      exact Quic.DeriveKeys.pos e.inputs.tls.bound (by omega)
    have hash := (locations e.inputs).hash
    change (tls s+616).toNat = (tls s).toNat+616 at hash
    simp only [within,pointers]
    omega

theorem Resident.roleEq (r : Resident base s t) (e : Entry base s) :
    t.mem.read64 (reg t 19+16) = s.mem.read64 (reg s 19+16) := by
  rw [r.owner,wordRead,wordRead]
  exact (r.frame e).role e.inputs

theorem Resident.allowed (r : Resident base s t) (e : Entry base s) :
    t.mem.read64 (reg t 19+16) = 0 ∨ t.mem.read64 (reg t 19+16) = 1 := by
  rw [r.roleEq e,wordRead]
  exact e.allowed

theorem Resident.move (r : Resident base s t) (mem : u.mem = t.mem) (sp : u.sp = t.sp)
    (live : u.status = t.status) (owner : reg u 19 = reg t 19) (block : tls u = tls t) :
    Resident base s u := by
  refine ⟨sp.trans r.sp,live.trans r.live,owner.trans r.owner,block.trans r.block,?_,?_,?_⟩
  all_goals rw [mem]
  · exact r.keep
  · exact r.slots
  · exact r.cells

def above (s : State) (a : Address) := a.toNat < s.sp.toNat - 1776 ∨ s.sp.toNat - 96 ≤ a.toNat

theorem disjoint (e : Entry base s) {a : Address} (w : writable (pointers base s) a) : free s a := by
  let g := e.inputs
  apply (off e).mpr
  rcases w with (((hash|x|y)|k)|z)
  · exact (digest g).apart _ hash
  · exact (AppKeys.slot g .client).apart _ x
  · exact (AppKeys.slot g .server).apart _ y
  · exact g.conn.apart _ (changed g k).1
  · exact g.conn.apart _ (component (i:=1896) g.conn (by decide) (k:=48) (by decide) _ z)

theorem Resident.advance (r : Resident base s t) (e : Entry base s)
    (sp : u.sp = t.sp) (live : u.status = .Running)
    (regs : ∀ i : Fin 11, reg u (BitVec.ofNat 5 (19+i.val)) = reg t (BitVec.ofNat 5 (19+i.val)))
    (keep : Retained t.mem u.mem)
    (stable : ∀ a, above s a → ¬writable (pointers base s) a → u.mem.cells a = t.mem.cells a) :
    Resident base s u := by
  have owner : reg u 19 = reg t 19 := regs 0
  have block : tls u = tls t := regs 1
  refine ⟨sp.trans r.sp,live,owner.trans r.owner,block.trans r.block,r.keep.trans keep,?_,?_⟩
  · intro i hi
    refine (stable _ ?_ (fun w => slotBusy e hi (disjoint e w))).trans (r.slots i hi)
    exact .inr (by rw [slotNat e hi];omega)
  · rintro a ⟨f,w⟩
    exact (stable _ (by unfold above;unfold free at f;omega) (by rw [scopeEq base] at w;exact w)).trans (r.cells a ⟨f,w⟩)

theorem smaller (e : Entry base s) {n : Nat} (h : n ≤ 1680) :
    Covers (bottom s) 1776 (stack s - BitVec.ofNat 64 n) n := by
  have := e.room
  have pos := stackNat e
  have eq := Quic.ExpandLabel.ARM64.minusNat (stack s) n (by omega)
  unfold Covers within
  rw [bottomNat e]
  intros
  omega

theorem initial (e : Entry base s) : Resident base s (saving base s 6) := by
  refine ⟨rfl,e.live,rfl,rfl,(prefixPath e).keeps,fun _ _ => rfl,?_⟩
  intro x w
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi w.1

end Quic.AppKeys.ARM64
