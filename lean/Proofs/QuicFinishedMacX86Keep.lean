import Proofs.QuicFinishedMacX86Resume
import Expected.QuicFinishedMacX86Supply

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect_eq)

theorem Saves.keep (h : Saves s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (lo : i < 1824) (hi : i+n ≤ 1768) : Saves s l :=
  fun k a b => (d.kept e.stack lo b (by omega)).trans (h k a b)

theorem Resident.keep (h : Resident base s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (hi : i+n ≤ 1768)
    (apart : i+n ≤ 1472 ∨ 1552 ≤ i) : Resident base s l := by
  have lo : i < 1824 := by omega
  refine ⟨h.saves.keep e d lo hi,h.headers.keep e d lo (by omega) (by omega),
    (collect_eq (d.payload e.stack (k:=1496) lo (by decide) (by omega))).trans h.result.key,
    fun _ a b => (d.outside e.stack (by omega) lo a).trans (h.result.frame _ a b),?_⟩
  intro q hq
  have hit := hq
  rw [digestLength] at hit
  rw [d.outside e.stack (by omega) lo (digestRange e.buffers hit).1]
  exact h.result.digest q hq

end Quic.FinishedMac.X86_64
