import Proofs.QuicKeyUpdateARM64DeriveCall
import Proofs.QuicKeyUpdateARM64NextCall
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



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}



open Quic.NextRxKeys.ARM64 (putPair pairCopy pairAway)
open Quic.ExpandLabel (collect collect_eq)
open Quic.TPWrite.ARM64.Access (store64)

def hp (s : State) := reg s 19+1688

theorem innerBound (e : Entry base s) : (inner s).toNat+16 ≤ 2^64 := by
  have := s.sp.isLt
  rw [innerNat e]
  omega

theorem hpBound (e : Entry base s) : (hp s).toNat+16 ≤ 2^64 :=
  (e.inputs.span (i:=1688) (k:=16) (by decide) (by decide)).bound

theorem hpLocation (space : reg t 21 = reg s 19+1336) : reg t 21+352 = hp s := by
  rw [space,BitVec.add_assoc];rfl

theorem scratchOutside (e : Entry base s) (f : above s a) : ¬within (inner s) 16 a := by
  have := e.room
  unfold above at f
  unfold within
  rw [innerNat e]
  omega

theorem Resident.mutate (r : Resident base s t) (e : Entry base s)
    (sp : u.sp = t.sp) (live : u.status = t.status) (owner : reg u 19 = reg t 19)
    (keep : Retained t.mem u.mem)
    (stable : ∀ a, above s a → ¬writable (pointers base s) a → u.mem.cells a = t.mem.cells a) :
    Resident base s u := by
  refine ⟨sp.trans r.sp,live.trans r.live,owner.trans r.owner,r.keep.trans keep,?_,?_⟩
  · intro i hi
    refine (stable _ ?_ (fun w => slotBusy e (by omega) (disjoint e w))).trans (r.slots i hi)
    exact .inr (by rw [slotNat e (by omega)];omega)
  · rintro a ⟨f,w⟩
    exact (stable _ (by unfold above;unfold free at f;omega) (by rw [scopeEq base] at w;exact w)).trans (r.cells a ⟨f,w⟩)

theorem Resident.saveHP (r : Resident base s t) (e : Entry base s)
    (mem : u.mem = putPair t.mem (hp s) (inner s))
    (sp : u.sp = t.sp) (live : u.status = t.status) (owner : reg u 19 = reg t 19) :
    Resident base s u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧
      collect u.mem.read8 (inner s) 16 = collect u.mem.read8 (hp s) 16 := by
  have stable (a : Address) (f : ¬within (bottom s) 1824 a) : u.mem.cells a = t.mem.cells a := by
    rw [mem]
    exact pairAway _ _ _ (innerBound e) _ (fun h => f (e.inputs.scratch a
      (show within (inner s) 32 a from ⟨h.1,by have := h.2;omega⟩)))
  have away : Outside (bottom s) 1824 t.mem.read8 u.mem.read8 :=
    fun a f => by simp only [Memory.read8,stable _ f]
  refine ⟨r.mutate e sp live owner ?_ ?_,away,?_⟩
  · rw [mem,putPair];exact store64 (store64 (Quic.TPWrite.ARM64.Access.keep _))
  · intro a f _
    rw [mem];exact pairAway _ _ _ (innerBound e) _ (scratchOutside e f)
  · have old : collect u.mem.read8 (hp s) 16 = collect t.mem.read8 (hp s) 16 :=
      away.readEq (e.inputs.span (i:=1688) (k:=16) (by decide) (by decide))
    rw [old,mem];exact pairCopy _ _ _

theorem Resident.restoreHP (r : Resident base s t) (e : Entry base s)
    (mem : u.mem = putPair t.mem (inner s) (hp s))
    (sp : u.sp = t.sp) (live : u.status = t.status) (owner : reg u 19 = reg t 19) :
    Resident base s u ∧ Change (bottom s) 1824 (pointers base s) 1688 16 t.mem.read8 u.mem.read8 ∧
      collect u.mem.read8 (hp s) 16 = collect t.mem.read8 (inner s) 16 := by
  refine ⟨r.mutate e sp live owner ?_ ?_,?_,?_⟩
  · rw [mem,putPair];exact store64 (store64 (Quic.TPWrite.ARM64.Access.keep _))
  · intro a _ f
    rw [mem]
    exact pairAway _ _ _ (hpBound e) _ (fun h => f (e.inputs.allow (i:=1688) (k:=16)
      (by decide) (by decide) h))
  · intro a _ far
    have same := pairAway t.mem (inner s) _ (hpBound e) a far
    simp only [mem,Memory.read8,same]
  · rw [mem];exact pairCopy _ _ _

theorem txPreserves (e : Entry base s) (h : AfterTx base s t u) :
    collect u.mem.read8 (inner s) 16 = collect t.mem.read8 (inner s) 16 := by
  apply collect_eq
  intro i hi
  have w := Quic.HkdfExtract.inside (innerBound e) hi
  have z : within (bottom s) 1824 (atByte (inner s) i) :=
    e.inputs.scratch _ (show within (inner s) 32 _ from ⟨w.1,by have := w.2;omega⟩)
  have same := h.2.2.2.2 _ w.1 (fun busy =>
    (e.inputs.span (i:=1656) (k:=48) (by decide) (by decide)).apart _ busy z)
  simp only [Memory.read8,same]

end Quic.KeyUpdate.ARM64
