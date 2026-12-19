import Proofs.QuicTPReadRISCV64ClearSites
import Proofs.QuicTPReadEraseCID

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


variable {yes : Bool}

def eraseStart (k : Identity) : Nat := cidOffset k + 4

def toClearLog (k : Identity) (_ : Buffers) : List Event :=
  []

theorem toClear (_ : Loaded l a) (c : Children RAMMachine)
    (back : CIDBack l a s (cidOffset k + 4) cur last wire q yes) :
    ∃ t, Route engine .linuxRV a.b c ((toClearLog k a.b).map Observation.step) s t ∧
      CIDBack l a t (eraseStart k) cur last wire q yes := by
  exact ⟨_,.block (.nil _) Scoped.empty,back⟩

theorem CIDBack.clearWord {off next n d : Nat}
    (h : CIDBack l a s off cur last wire q yes) (e : Loaded l a)
    (zero : cleared .linuxRV a.b (bytes a s) n)
    (small : n < 4) (whereAt : d = stageOffset .linuxRV - 64 + 8*n)
    (pc : At (a := a) l t next)
    (keep : Retained s t) (store : bytes a t = written (bytes a s) (cell .linuxRV a.b d) 0) :
    CIDBack l a t next cur last wire q yes ∧ cleared .linuxRV a.b (bytes a t) (n+1) := by
  have pos : d = 112 + 8*n := by exact whereAt
  have bound : d+8 ≤ stageOffset .linuxRV := by change d+8 ≤ 176;omega
  have al : d%8 = 0 := by omega
  have b := h.loop
  obtain ⟨done,result,finish⟩ := cleared.next e.geometry zero small whereAt store
  obtain ⟨mem,_⟩ := b.mem.spill e.geometry bound al (by intro i hi;simp [saved] at hi;omega) store
  exact ⟨⟨⟨pc,keep.word (by decide) b.sp,keep.word (by decide) b.conn,
    keep.word (by decide) b.cursor,keep.word (by decide) b.stop,keep.word (by decide) b.seen,
    mem⟩,keep.word (by decide) h.finish,result.trans h.result⟩,done⟩

end Quic.TPRead.RISCV64
