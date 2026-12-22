import Proofs.QuicMessageHashRISCV64Update

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {off off' i j k n : Nat} {next v x : Address}

theorem written (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) :
    HasWord (set t next k v) j x := h.keep ne

theorem retained {d : BitVec (8 * n)} (_pos : At p base s (store p t next a n d) off')
    (h : HasWord t j x) : HasWord (store p t next a n d) j x := h.stored

def wr (base : Address) (off : Nat) (a : Address) (n : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(.write,a,n)]⟩

def rd (base : Address) (off : Nat) (a : Address) (n : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(.read,a,n)]⟩

def headerLog (base a : Address) :=
  [quiet base 34,wr base 38 (a+728) 1,wr base 42 (a+729) 1,
    wr base 46 (a+730) 1,quiet base 50,wr base 54 (a+731) 1]

theorem headerPath (e : Entry p base s perm) (h34 : StateAt p base s t 34 0) :
    ∃ u, Path base t (headerLog base (tls s)) u ∧ StateAt p base s u 58 4 := by
  obtain ⟨p34,a38⟩ := h34.pos.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 254 site34
  have h38 := h34.setReg a38 (by decide) (by decide)
  obtain ⟨p38,a42⟩ := h38.pos.store1 e h38.bp (written a38 (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 5 (by decide))) 728 site38
    (d:=offset (tls s) (728+0)) rfl (byteGrant s (by decide)) (Nat.mod_one _)
  have h42 := h38.putByte e a42 (by decide) rfl
  simp only [observe,reg18 h38.bp] at p38
  obtain ⟨p42,a46⟩ := h42.pos.store1 e h42.bp (zero _)
    (.inr (valid 18 (by decide))) (.inl rfl) 729 site42
    (d:=offset (tls s) (728+1)) rfl (byteGrant s (by decide)) (Nat.mod_one _)
  have h46 := h42.putByte e a46 (by decide) rfl
  simp only [observe,reg18 h42.bp] at p42
  obtain ⟨p46,a50⟩ := h46.pos.store1 e h46.bp (zero _)
    (.inr (valid 18 (by decide))) (.inl rfl) 730 site46
    (d:=offset (tls s) (728+2)) rfl (byteGrant s (by decide)) (Nat.mod_one _)
  have h50 := h46.putByte e a50 (by decide) rfl
  simp only [observe,reg18 h46.bp] at p46
  obtain ⟨p50,a54⟩ := h50.pos.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 32 site50
  have h54 := h50.setReg a54 (by decide) (by decide)
  obtain ⟨p54,a58⟩ := h54.pos.store1 e h54.bp (written a54 (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 5 (by decide))) 731 site54
    (d:=offset (tls s) (728+3)) rfl (byteGrant s (by decide)) (Nat.mod_one _)
  have h58 := h54.putByte e a58 (by decide) rfl
  simp only [observe,reg18 h54.bp] at p54
  exact ⟨_,p34.trans (p38.trans (p42.trans (p46.trans (p50.trans p54)))),h58⟩

end Quic.MessageHash.RISCV64
