import Proofs.QuicFramesOutARM64StoreRef
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

def pointRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+932,4,[]⟩,
   ⟨b.entry+936,4,[]⟩]

theorem pointRefScope (e : Loaded l a) : Scoped os.profile a.b (pointRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 932)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 936)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pointRef (e : Loaded l a) (h : Active a s 932 n)
    {c : Address} (bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)) :
    ∃ t, Path engine os.profile a.b (pointRefLog os.profile a.b) s t ∧ BeforeRecord a m n c t := by
  have p0 : s.pc = a.b.entry+932 := h.pc
  let u1 := inst932 s
  have r0 := at_inst932 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+932,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+936 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst936 u1
  have r1 := at_inst936 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+936,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+940 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨_,r0.append (r1),⟨h.frame,p2,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank,h.packet,?_⟩
  change s.sp+80 = _
  rw [h.sp];cases os <;> rfl

def cryptoPointLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+944,4,[]⟩]

theorem cryptoPointScope (e : Loaded l a) : Scoped os.profile a.b (cryptoPointLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 944)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoPoint (e : Loaded l a) (h : Active a s 944 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (cryptoPointLog os.profile a.b) s t ∧ BeforeMark a m n .crypto t := by
  have p0 : s.pc = a.b.entry+944 := h.pc
  let u1 := inst944 s
  have r0 := at_inst944 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+944,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+948 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank,?_⟩
  change reg s 23 + 40 = _
  rw [h.packet]

def pingPointLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1128,4,[]⟩]

theorem pingPointScope (e : Loaded l a) : Scoped os.profile a.b (pingPointLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingPoint (e : Loaded l a) (h : Active a s 1128 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (pingPointLog os.profile a.b) s t ∧ BeforeMark a m n .ping t := by
  have p0 : s.pc = a.b.entry+1128 := h.pc
  let u1 := inst1128 s
  have r0 := at_inst1128 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+1128,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+1132 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank,?_⟩
  change reg s 23 + 40 = _
  rw [h.packet]

end Quic.FramesOut.ARM64
