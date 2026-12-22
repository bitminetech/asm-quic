import Proofs.QuicMaybeKeyUpdateARM64Restore
import Proofs.QuicMaybeKeyUpdateFinish

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Crypto.ARM64.Imported (InstructionObservation)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPWrite.ARM64.Access (Retained instruction keep)

theorem Path.keeps {log} (h : Path base s log t) : Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @next k i s t tail _ _ _ _ _ ih =>
    exact MemoryFrame.trans (instruction s i) ih


theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1920 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1920 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega


theorem prefixOutside (e : Entry base s) : Outside (bottom s) 1920 s.mem.read8 (saves s 6).read8 := by
  intro a f
  have eq : (saves s 6).cells a = s.mem.cells a := by
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e hi ((off e).mpr f)
  simp only [Memory.read8,eq]

structure Ready (base : Address) (s t : State) (k : Nat) : Prop where
  pc : t.pc = offset base (4*k)
  live : t.status = .Running
  sp : t.sp = stack s
  conn : reg t 19 = reg s 19
  st : reg t 27 = reg s 27
  mem : t.mem = saves s 6

theorem start (e : Entry base s) : Ready base s (saving base s 6) 7 :=
  ⟨rfl,e.live,rfl,rfl,rfl,rfl⟩

theorem Ready.image (r : Ready base s t k) (e : Entry base s) : HasImage base t.mem := by
  rw [r.mem];exact saveImage e 6 (by decide)

theorem Ready.keep (r : Ready base s t k) (e : Entry base s) : Retained s.mem t.mem := by
  rw [r.mem];exact (prefixPath e).keeps

theorem Ready.readConn (r : Ready base s t k) (e : Entry base s)
    {i : Address} (h : i ∈ [8,72,2008,2016,1352,2024]) :
    t.mem.canRead (reg t 19+i) 8 = true := by
  rw [r.conn];exact (r.keep e).readable _ _ (e.readConn i h)

theorem Ready.field (r : Ready base s t k) (e : Entry base s) {i : Nat} (hi : i+8 ≤ 2520) :
    t.mem.read64 (atByte (reg t 19) i) = Quic.CrxTouches.Registered.read64 s.mem.read8 (atByte (reg s 19) i) := by
  rw [r.conn,r.mem,wordRead]
  apply Quic.InstallKeys.wordSame
  exact fun _ h => prefixOutside e _ ((e.layout.part hi (by decide)).away h)

theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem equalFlag (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

theorem sentinel (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
  have := x.isLt
  omega

end Quic.MaybeKeyUpdate.ARM64
