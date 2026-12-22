import Expected.QuicDeriveKeysARM64Outcome
import Proofs.QuicDeriveKeysARM64Restore
import Proofs.QuicDeriveSecretARM64Bridge
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Part} {done : List UInt8}

def resume (base : Address) : Part → Address
  | .key => base+68
  | .iv => base+100
  | .hp => base+136

structure Resident (base : Address) (s t : State) (done : List UInt8) : Prop where
  sp : t.sp = stack s
  live : t.status = .Running
  keep : Retained s.mem t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, clear s a → t.mem.cells a = s.mem.cells a
  progress : Progress (bottom s) 1504 (pointers base s) s.mem.read8 t.mem.read8 done

structure Held (s t : State) : Prop where
  src : reg t 19 = reg s 0
  dst : reg t 20 = reg s 1

structure Ready (base : Address) (s t : State) (k : Part) (done : List UInt8) : Prop
    extends Resident base s t done, Held s t where
  pc : t.pc = expandPC base
  link : reg t 30 = resume base k
  params : Quic.ExpandLabel.ARM64.pointers t = args (pointers base s) k

structure Returned (base : Address) (s t : State) (k : Part) (done : List UInt8) : Prop
    extends Resident base s t done, Held s t where
  pc : t.pc = resume base k
  result : reg t 0 = atByte (atByte (reg s 1) k.start) k.length

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1504 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1504 a := by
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

theorem outputPart (e : Entry base s) (h : within (atByte (reg s 1) k.start) k.length a) :
    within (reg s 1) 48 a := by
  have fit : (reg s 1).toNat + 48 ≤ 2^64 := e.inputs.output.bound
  have start : k.start < 48 := by cases k <;> decide
  have stop : k.start + k.length ≤ 48 := by cases k <;> decide
  unfold within at *
  rw [pos fit start] at h
  omega

theorem Ready.low (r : Ready base s t k done) : Quic.ExpandLabel.ARM64.bottom t = bottom s := by
  rw [Quic.ExpandLabel.ARM64.bottom,r.sp]
  unfold stack bottom
  bv_omega

theorem Ready.addr (r : Ready base s t k done) :
    Quic.ExpandLabel.ARM64.reg t 6 = atByte (reg s 1) k.start := congrArg Quic.ExpandLabel.Args.dst r.params

theorem Ready.len (r : Ready base s t k done) :
    (Quic.ExpandLabel.ARM64.reg t 5).toNat = k.length := by
  have eq : Quic.ExpandLabel.ARM64.reg t 5 = BitVec.ofNat 64 k.length :=
    congrArg Quic.ExpandLabel.Args.length r.params
  rw [eq]
  cases k <;> decide

theorem Ready.apart (r : Ready base s t k done) (e : Entry base s)
    (h : clear s a) : Quic.ExpandLabel.ARM64.free t a := by
  unfold Quic.ExpandLabel.ARM64.free Quic.ExpandLabel.ARM64.stackFree
  rw [r.sp,stackNat e,r.addr,r.len]
  have w := h.1
  unfold free at w
  exact ⟨by omega,fun d => h.2 (outputPart e d)⟩

end Quic.DeriveKeys.ARM64
