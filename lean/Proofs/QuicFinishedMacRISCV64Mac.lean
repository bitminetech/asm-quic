import Proofs.QuicFinishedMacRISCV64Bind

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract (Stack plus)
open Quic.HkdfExtract.RISCV64 (Area Loaded)
open Direct (ChildEffect Inner DirectCall)
open Native (Match)
variable {c d : CPU}

open Quic.HkdfExtract (Header Filled encoded block input valid_present)
open Quic.ExpandLabel (collect collect_size)

abbrev salt (p : Placement) (s t : RAMMachine) := some (collect (view p t).byteAt (offset (bottom s) 1656) 32)
abbrev ikm (p : Placement) (s t : RAMMachine) := some (collect (view p t).byteAt (offset (bottom s) 1712) 32)

theorem memWord (h : Match (scope p base s t perm) t c) (a : Addr) :
    c.mem.read64 a = rd p t a := by
  rw [← readValue_eight,← h.mirror.read]
  rfl

theorem encode (e : Entry p base s perm) (h : Match (scope p base s t perm) t c)
    (hi : k+24 < 400) (hd : Header (rd p t) (offset (stack s) k)) :
    EncodedByteList c.mem (offset (stack s) k)
      (block (some (collect (view p t).byteAt (offset (bottom s) (1520+(k+24))) 32))) := by
  rw [← localAddr]
  have ne : atByte (stack s) (k+24) ≠ 0 := by
    intro bad
    have eq := (floor e).index hi
    rw [bad] at eq
    simp at eq
  have eq : input (view p t).byteAt (atByte (stack s) (k+24)) =
      some (collect (view p t).byteAt (offset (stack s) (k+24)) 32) := if_neg ne
  rw [← eq]
  apply encoded (hd.keep (fun _ _ => memWord h _))
  change Filled _ _ _ (atByte (atByte (stack s) k) 24)
  rw [plus]
  exact Filled.copy ne (fun _ _ => (h.mirror _).symm)

theorem ready (e : Entry p base s perm) (g : Launched p base s t) :
    DirectCall (hmacPC base) (macLow s) (dst s) (cpu p base t perm) (salt p s t) (ikm p s t) := by
  have h := matched (perm:=perm) g
  refine ⟨area e,⟨e.stackRead _,e.stackWrite _,e.outputWrite _⟩,
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),
    grant e g _ (by simp [bodies]),shaGrant e g,
    ?_,rfl,(reg2Eq g h).trans (macStack s).symm,(reg10Eq g h).trans (stackSlot s 14).symm,
    (reg11Eq g h).trans (stackSlot s 21).symm,(reg12Eq g h).trans (stackSlot s 28).symm,
    reg13Eq g h,by rw [salt,valid_present,collect_size],by rw [ikm,valid_present,collect_size],?_,?_,?_⟩
  · change ((cpu p base t perm).reg 1).toNat % 2 = 0
    rw [reg1Eq g h,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := e.aligned
    omega
  · rw [show atByte (macLow s) 1024 = offset (stack s) 112 from stackSlot s 14]
    exact encode (k:=112) e h (by decide) g.held.headers.salt
  · rw [show atByte (macLow s) 1080 = offset (stack s) 168 from stackSlot s 21]
    exact encode (k:=168) e h (by decide) g.held.headers.ikm
  · rw [show atByte (macLow s) 1136 = slot s 28 from stackSlot s 28,memWord h]
    exact g.capacity


end Quic.FinishedMac.RISCV64
