import Proofs.QuicTPReadRISCV64First
import Proofs.QuicTPReadDecoderBinding
import Expected.QuicVgetRISCV64Baseline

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : RAMMachine} {k : ReadKind}

theorem childBase (e : Loaded l a) (k : ReadKind) :
    a.b.child .varint = (a.calls (decoderSite k)).actualEntry := by
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .varint by cases k <;> rfl] at child
  exact child

theorem CallFrame.reader (h : CallFrame a s) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have keep := h.ram _ (e.protectedCode _ (.inl (e.geometry.site (d := i) hi)))
  exact (congrArg (fun x : Option (BitVec 8) => x.getD 0) keep.symm).trans (e.wrapper i hi)

theorem Arrived.certify (h : Arrived a k origin s cur last wire)
    (e : Loaded l a) (z : DecoderGrant a) :
    ∃ d, Quic.Vget.RISCV64.LoadedEntry .linux (a.calls (decoderSite k)) (decoderContext a k s d) := by
  obtain ⟨d,core⟩ := h.entry e z
  have aligned : (a.b.child .varint).toNat % 4 = 0 := by
    rw [childBase e k,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    cases k <;> decide +kernel
  have link : Vget.Registered.LinkedCall .linuxRV (a.calls (decoderSite k))
      (mappedRead a.physical s) (arg .linuxRV a.b 16) := by
    have same : decoderSite k = leafCall .linuxRV k := by cases k <;> rfl
    rw [same]
    exact decoderBinding k e.geometry e.incoming.1 e.link e.located (h.frame.reader e)
  exact ⟨d,core,childBase e k,aligned,z.padded,(e.geometry.decoderCode z.padded z.separate).1,
    rfl,link,(resumeAddress e k).symm⟩

end Quic.TPRead.RISCV64
