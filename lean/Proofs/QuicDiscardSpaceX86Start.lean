import Proofs.QuicDiscardSpaceLoans
import Proofs.QuicDiscardSpaceX86Boot
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

open Quic.HeapAlloc (Write readLE)

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p - 8 := by cases os <;> rfl

theorem child_scope (g : Geometry os.profile p) :
    inside (p.stackWrite os.profile) (frame p - 8) 8 := by
  have fit := g.child_area
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at fit
  exact fit


def pushed (p : Buffers) (m : Mem) (v : Address) :=
  m.writeSize .q (frame p - 8) v

theorem pushed_frame (g : Geometry os.profile p) (m : Mem) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (pushed p m v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in (r := p.stackWrite os.profile)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid)
      (child_scope g) hi

theorem pushed_link (g : Geometry os.profile p) (m : Mem) (v : Address) :
    (pushed p m v).readSize .q (frame p-8) = v := by
  let a := frame p-8
  let value := v
  have endFit : a.toNat + 8 ≤ 2^64 := Nat.le_trans (g.stack_read (child_scope g)).2 g.stackValid
  change (m.writeSize .q a value).readSize .q a = value
  apply BitVec.eq_of_toNat_eq
  rw [← Quic.HeapFree.X86_64.le64 _ _ endFit]
  have written (q : Nat) :
      bytes (m.writeSize .q a value) q = (Write.mk a.toNat 8 value.toNat).apply (bytes m) q := by
    have eq := Quic.HeapFree.X86_64.write8_bytes m a.toNat value q endFit
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    unfold bytes
    rw [eq]
    unfold Write.apply
    split
    · rename_i fit
      have digit := Quic.HeapFree.X86_64.toLE_shift 8 value (q-a.toNat) (by omega)
      exact digit.symm
    · rfl
  have eq := StreamDrop.readLE_agree (base := a.toNat) (other := a.toNat) (width := 8)
    (fun i _ => written (a.toNat + i))
  rw [eq, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt

theorem pushed_keep (p : Buffers) (m : Mem) (v : Address) {i : Nat} (fit : i+8 ≤ 112) :
    (pushed p m v).readSize .q (slot p i) = m.readSize .q (slot p i) := by
  let a := frame p - 8
  have w : MemoryFrame (fun q => ∃ j < 8, q = a + BitVec.ofNat 64 j) m (pushed p m v) :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  apply w.read64
  intro j hj
  rintro ⟨k,hk,bad⟩
  have eq : BitVec.ofNat 64 i + BitVec.ofNat 64 j =
      -(8 : Address) + BitVec.ofNat 64 k := by
    unfold slot a at bad
    bv_omega
  have sum : BitVec.ofNat 64 (i + j + 8) = BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add,BitVec.ofNat_add,eq]
    bv_omega
  have ord := congrArg BitVec.toNat sum
  simp only [BitVec.toNat_ofNat] at ord
  omega

theorem Spills.push {m : Mem} (h : Spills p s m) (w : Address) :
    Spills p s (pushed p m w) :=
  ⟨(pushed_keep p m w (i := 96) (by decide)).trans h.savedrbx,
    (pushed_keep p m w (i := 88) (by decide)).trans h.savedrbp,
    (pushed_keep p m w (i := 80) (by decide)).trans h.savedr12,
    (pushed_keep p m w (i := 72) (by decide)).trans h.savedr13,
    (pushed_keep p m w (i := 64) (by decide)).trans h.savedr14,
    (pushed_keep p m w (i := 56) (by decide)).trans h.savedr15,
    (pushed_keep p m w (i := 104) (by decide)).trans h.link⟩

structure Launched (a : Invocation os) (k : Site) (s : Cpu) : Prop where
  pc : s.rip = childEntry (buffers a) k
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a) - 8
  link : s.mem.readSize .q s.regs.rsp = linkPC (buffers a) k
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem launch_site (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k)) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have w := pushed_frame e.geometry s.mem (linkPC p k)
  refine ⟨launch_run a s (h.image e) h.running h.sp k pc (targets k),⟨rfl,h.running,rfl,pushed_link e.geometry _ _,
    h.fixed,h.saved.push _,h.writes.trans (w.weaken fun _ => Or.inr)⟩,?_⟩
  exact keep_state w e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.DiscardSpace.Machine.X86_64
