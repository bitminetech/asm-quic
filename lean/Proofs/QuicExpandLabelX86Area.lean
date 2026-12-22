import Expected.QuicExpandLabelX86Scope
import Proofs.QuicHkdfExtractX86Path
import Proofs.QuicExpandLabelLayout
import Proofs.AsmCrypto.HKDFSHA256.X86ExpandEqual

namespace Quic.ExpandLabel.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Quic.HkdfExtract (atByte within Stack slice plus)
open Quic.HkdfExtract.X86_64 (Grants Images Run path)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : Val} {s t u : Cpu} {x y : Input}

theorem Area.contained (a : Area base low) (p : Val) (hit : writable low p) : within low 1440 p := by
  rcases hit with h|h|h
  · exact a.stack.sub (i:=1064) (j:=208) (by decide) (by decide) _ h
  · exact a.stack.sub (i:=1272) (j:=88) (by decide) (by decide) _ h
  · exact a.stack.sub (i:=0) (j:=864) (by decide) (by decide) _ h

theorem Area.allowed (a : Area base low) (p : Val) (hit : (grants base low).read p) :
    canonical p = true := by
  rcases hit with (h|h|h|h)|h
  · exact a.textValid _ h
  · exact a.stackValid _ (a.stack.sub (i:=896) (j:=56) (by decide) (by decide) _ h)
  · exact a.stackValid _ (a.stack.sub (i:=952) (j:=104) (by decide) (by decide) _ h)
  · exact a.stackValid _ (a.stack.sub (i:=1056) (j:=8) (by decide) (by decide) _ h)
  · exact a.stackValid _ (a.contained _ h)

theorem Area.blocked (a : Area base low) (p : Val) (hit : text base p) :
    ¬ (grants base low).write p := fun w => a.readOnly p hit (a.contained p w.1)

theorem Area.slot (a : Area base low) (off n : Nat) (fits : off+n ≤ 1440) (len : 8 ≤ n)
    (read : ∀ p, within (atByte low off) n p → (grants base low).read p) :
    ReadWord (grants base low).authority (atByte low off) := by
  intro i hi
  have h := read _ (caller_region_contains_offset (slice low off n)
    (a.stack.valid (by omega) fits) i (Nat.lt_of_lt_of_le hi len))
  exact ⟨a.allowed _ h,h⟩

theorem rights (base low : Val) :
    ScopedAuthority ((buffers low 864 896).scope (expandCode base)) (grants base low).authority :=
  ⟨fun _ h => h,fun _ h => h.1,fun _ h => Or.inl (Or.inl h)⟩

end Quic.ExpandLabel.X86_64
