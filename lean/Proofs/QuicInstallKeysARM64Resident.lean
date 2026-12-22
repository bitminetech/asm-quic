import Proofs.QuicInstallKeysARM64Bridge
import Proofs.QuicInstallKeysARM64Restore
namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Direction} {done : List UInt8}


def resume (base : Address) : Direction → Address
  | .rx => base+68
  | .tx => base+80

structure Resident (base : Address) (s t : State) (done : List UInt8) : Prop where
  sp : t.sp = stack s
  live : t.status = .Running
  keep : Retained s.mem t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, clear s a → t.mem.cells a = s.mem.cells a
  progress : Progress (bottom s) 1600 (pointers base s) s.mem.read8 t.mem.read8 done

structure Held (base : Address) (s t : State) : Prop where
  space : reg t 21 = record (pointers base s)
  tx : reg t 23 = (args (pointers base s) s.mem.read8 .tx).secret

structure Ready (base : Address) (s t : State) (k : Direction) (done : List UInt8) : Prop
    extends Resident base s t done, Held base s t where
  pc : t.pc = childPC base
  link : reg t 30 = resume base k
  params : Quic.DeriveKeys.ARM64.pointers (childPC base) t = args (pointers base s) s.mem.read8 k

structure Returned (base : Address) (s t : State) (k : Direction) (done : List UInt8) : Prop
    extends Resident base s t done, Held base s t where
  pc : t.pc = resume base k
  result : reg t 0 = atByte (record (pointers base s)) k.start + 48

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1600 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1600 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega

theorem Resident.image (r : Resident base s t done) (e : Entry base s) :
    HasImage base t.mem :=
  keptImage e (fun a h g => r.cells a ⟨h,g⟩)

theorem Resident.move (r : Resident base s t done) (mem : u.mem = t.mem)
    (sp : u.sp = t.sp) (live : u.status = .Running) : Resident base s u done := by
  refine ⟨sp.trans r.sp,live,?_,?_,?_,?_⟩ <;> rw [mem]
  · exact r.keep
  · exact r.slots
  · exact r.cells
  · exact r.progress

theorem start (e : Entry base s) : Resident base s (saving base s 6) [] := by
  have same (a : Address) (f : free s a) : (saves s 6).cells a = s.mem.cells a := by
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e hi f
  refine ⟨rfl,e.live,(prefixPath e).keeps,fun _ _ => rfl,fun a h => same a h.1,beginFrame ?_⟩
  intro a far
  change (saves s 6).read8 a = _
  simp only [Memory.read8,same a ((off e).mpr far)]

end Quic.InstallKeys.ARM64
