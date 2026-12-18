import Proofs.QuicOnStopSendingSlot
import Proofs.QuicStreamResetLocalBits

namespace Quic.OnStopSending.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordPreserved submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.PeerStream.Registered (Agree resolvedSlot)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v x : Address}


theorem bitFourteen (v : BitVec 64) : (v &&& 16384 = 0) ↔ v.getLsbD 14 = false := by
  constructor
  · intro eq
    have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 14) eq
    simpa using atBit
  · intro zero
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have mask : (16384 : BitVec 64).getLsbD i = decide (i = 14) := by
      change (BitVec.ofNat 64 (2^14)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      by_cases h : i = 14 <;> simp [h, Ne.symm]
    rw [BitVec.getLsbD_and, mask]
    by_cases h : i = 14
    · subst i; simpa using zero
    · simp [h]

variable (r : Resources b m)

def location (d : Nat) := pointer r + BitVec.ofNat 64 d
def flags := StreamResetLocal.flags (resolved r).arena (resolved r).offset
def already := (flags r).getLsbD 11
def told := (flags r).getLsbD 14
def codeWord := BitVec.ofNat 64 r.errorCode.val
def notify := resetFlags (flags r)

theorem codeNat : (codeWord r).toNat = r.errorCode.val := by
  rw [codeWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (errorCode_lt r)]

theorem test_reset : flags r &&& 2048 = 0 ↔ already r = false :=
  StreamResetLocal.bitEleven _

theorem test_told : (flags r ||| 2560) &&& 16384 = 0 ↔ told r = false := by
  rw [bitFourteen]
  simp [told]

theorem notify_done : (notify r).getLsbD 8 = (flags r).getLsbD 8 := by
  unfold notify resetFlags
  split <;> simp

structure Field (d : Nat) : Prop where
  pos : (location r d).toNat = b.state.toNat + ((resolved r).offset + d)
  scope : inside b.arena (location r d) 8
  fit : (location r d).toNat + 8 ≤ 2^64
  aligned : (location r d).toNat % 8 = 0

theorem field (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (d : Nat) (fit : d ≤ 64) (aligned : d % 8 = 0) : Field r d := by
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.state
  have bounds := selected_bounds r nz
  have := g.stateAlign
  have eq : (location r d).toNat = b.state.toNat + ((resolved r).offset + d) := by
    unfold location pointer selected
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_nat (r := b.arena) (d := (resolved r).offset + d) (w := 8) g.state
      (by change _ ≤ b.extent; omega) (by decide)
  refine ⟨eq,?_,?_,?_⟩ <;> simp only [inside,Buffers.arena,eq] <;> omega

theorem readFlags (f : Field r 48)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    wordAt mem (location r 48) = flags r := by
  have valid := f.scope
  simp only [inside,Buffers.arena,f.pos] at valid
  unfold wordAt flags StreamResetLocal.flags StreamDrop.flagsField
  rw [f.pos,← same.read (k := (resolved r).offset + 48) (w := 8) (by omega)]
  apply congrArg (BitVec.ofNat 64)
  unfold readLE view
  simp only [Nat.add_assoc]

theorem putField {d : Nat} {model : Bytes} (f : Field r d)
    (same : Agree b.extent (view mem b.state) model) (w : Address) :
    Agree b.extent (view (written mem (location r d) w) b.state)
      ((Write.mk ((resolved r).offset + d) 8 w.toNat).apply model) := by
  apply PeerStream.Registered.Agree.trans _ (same.write _)
  intro i _
  simp only [written,view,Write.apply,f.pos,Nat.add_assoc,
    Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

def updated (mem : Bytes) :=
  written (written (written mem (location r 56) (codeWord r))
    (location r 64) (codeWord r)) (location r 48) (notify r)

theorem writes (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    Agree b.extent (view (updated r mem) b.state) (update (resolved r) r.errorCode) := by
  have first := putField r (field r g nz 56 (by decide) (by decide)) same (codeWord r)
  have second := putField r (field r g nz 64 (by decide) (by decide)) first (codeWord r)
  have last := putField r (field r g nz 48 (by decide) (by decide)) second (notify r)
  rw [codeNat] at last
  exact last

theorem preserves (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    {region : Region} (dis : b.arena.Disjoint region) (slot : inside region x 8) (buf : Bytes) :
    wordAt (updated r buf) x = wordAt buf x := by
  unfold updated
  rw [arena_preserves (field r g nz 48 (by decide) (by decide)).scope dis slot,
    arena_preserves (field r g nz 64 (by decide) (by decide)).scope dis slot,
    arena_preserves (field r g nz 56 (by decide) (by decide)).scope dis slot]

end Quic.OnStopSending.Registered
