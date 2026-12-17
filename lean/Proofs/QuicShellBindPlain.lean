import Proofs.QuicShellBindFlow

namespace Quic.ShellUDP.Bind
open Quic.ShellBind (Input Replies Allowed)
open Quic.Put24.Contract (Profile)
open Quic.Baseline
open Quic.ShellSockaddr (OS)

variable {p : Key} {a : Profile} {os : OS} {w : Input} {e : Replies} {q : Query}

/-- Native requests that return an integer without writing caller buffers. -/
inductive Plain : Query → Prop where
  | socket (d k v) : Plain (.provider (.socket d k v))
  | ioctl (fd k v) : Plain (.provider (.ioctl fd k v))
  | option (fd l k v) : Plain (.provider (.option fd l k v))
  | attach (fd bs) : Plain (.provider (.bind fd bs))
  | close (fd) : Plain (.provider (.close fd))
  | cleanup : Plain (.provider .cleanup)

theorem Plain.noWrites (h : Plain q) (a : Profile) (p : Key) (x : Address) :
    ¬ supplied a p q x := by cases h <;> exact id

theorem narrowHandle {v : Word} (small : v.toNat < 2^31) :
    (v.setWidth 32).zeroExtend 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

theorem socketWitness (grants : Allowed os w e) :
    ∃ v, socketReturned os v e.socket := by
  cases eq : e.socket with
  | none => exact ⟨-1,by cases os <;> simp only [socketReturned] <;> decide⟩
  | some fd =>
    refine ⟨fd,?_⟩
    rw [socketReturned]
    split
    · rename_i mac
      have fit := (grants.acquired fd eq).1
      rw [mac,ShellBind.validHandle,if_neg (by decide)] at fit
      exact narrowHandle fit
    · rfl

def failedSocket (os : OS) (v : Word) : Prop :=
  match os with
     | .linux => 2^64 - 4095 ≤ v.toNat
     | .macos => (v.setWidth 32).msb = true
     | .windows => v = -1

theorem socketFailed {v : Word} (grants : Allowed os w e)
    (h : socketReturned os v e.socket) :
    failedSocket os v ↔ e.socket = none := by
  cases eq : e.socket with
  | none =>
    rw [eq] at h
    cases os <;> simp only [socketReturned] at h <;> simp only [iff_true]
    · exact h
    · change (v.setWidth 32).msb = true
      rw [h];decide
    · exact h
  | some fd =>
    rw [eq] at h
    have fit := (grants.acquired fd eq).1
    cases os <;> simp [socketReturned,ShellBind.validHandle,failedSocket] at h fit ⊢
    · subst fd;omega
    · rw [← h] at fit
      simp only [BitVec.toNat_setWidth] at fit
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_setWidth]
      simp <;> omega
    · exact h.symm ▸ fit

theorem Plain.response (h : Plain q) (grants : Allowed (platform a) w e) (p : Key) :
    ∃ v, ∀ read family readInt, Returned a p e v read family readInt q := by
  have same (v : Word) : nativeInt (platform a) v v := by unfold nativeInt;split <;> rfl
  cases h with
  | socket =>
    obtain ⟨v,hv⟩ := socketWitness grants
    exact ⟨v,fun _ _ _ => hv⟩
  | ioctl => exact ⟨e.nonblock.zeroExtend 64,fun _ _ _ => by
      change ((e.nonblock.zeroExtend 64).setWidth 32) = _
      simp [BitVec.zeroExtend]⟩
  | option _ level key =>
    exact ⟨if level = 41 then e.only else if key = 8 ∨ key = 0x1002 then
      e.receiveBuffer else e.sendBuffer,fun _ _ _ => same _⟩
  | attach => exact ⟨e.bind,fun _ _ _ => same _⟩
  | close => exact ⟨e.release.close,fun _ _ _ => same _⟩
  | cleanup => exact ⟨e.release.cleanup,fun _ _ _ => rfl⟩

theorem nativeInt.low {v code : Word} (h : nativeInt os v code) :
    v.setWidth 32 = code.setWidth 32 := by
  unfold nativeInt at h
  split at h
  · rw [h]
  · exact h

theorem linuxSuccess {v : Word} (h : ShellClose.Allowed .linux v) :
    v = 0 ↔ v.setWidth 32 = 0 := by
  constructor
  · rintro rfl;rfl
  intro eq
  have low := congrArg BitVec.toNat eq
  change (v.setWidth 32).toNat = 0 at low
  rw [BitVec.toNat_setWidth] at low
  rw [ShellClose.Allowed,if_pos rfl] at h
  have := v.isLt
  exact h.elim id (by intro bad;exfalso;omega)

end Quic.ShellUDP.Bind
