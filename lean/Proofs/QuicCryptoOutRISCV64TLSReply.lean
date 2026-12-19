import Proofs.QuicCryptoOutRISCV64Trace
import Proofs.QuicCryptoOutRecorded
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


attribute [local irreducible] Input.used HeapAlloc.readLE

variable {es : List TlsAppend.Access}

theorem tlsByte (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (Quic.TlsAppend.RISCV64.liveByte (guest a s) s v) := by
  unfold bytes mappedBytesView
  rw [if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem canonicalRun (w : appendWitness a s t es) :
    Quic.TlsAppend.RISCV64.AlignedRun a.calls.append (guest a s) es {guest a s with machine := t} := by
  obtain ⟨_,u,r,rfl⟩ := w
  exact ⟨r.1,rfl⟩

structure TLSReply (a : Invocation) (s t : RAMMachine) : Prop where
  output : Appended .linuxRV a.b a.x (bytes a s) (bytes a t)
  pc : t.regs.get? .PC = some (a.b.entry + 142)
  frame : ResidentFrame a.footprint s t

theorem Transfer.post (e : Loaded load a) (k : Transfer a s) (w : appendWitness a s t es) :
    TLSReply a s t := by
  have l := e.input.leases e.geometry
  have valid : (Region.mk (a.b.tls a.x) 8).Valid := subvalid e.geometry.state l.count
  have run := canonicalRun w
  have h := w.1
  obtain ⟨abi,out⟩ := appendedOfRun (p := .linuxRV) (b := a.b) (x := a.x)
    (m := bytes a s) (n := bytes a t) (Quic.TlsAppend.RISCV64.registered) (coverage_checked).2
    (l := a.calls.append) (s := guest a s) (t := {guest a s with machine := t}) (es := es)
    h run (k.key e) k.args.good
    (tlsByte a s) (tlsByte a t)
    (mappedWord (a := a) (s := t) (v := a.b.tls a.x) (m := bytes a t) valid rfl)
  have pc : t.regs.get? .PC = some (TlsAppend.continuation a.calls.append) := abi.1
  rw [Transfer.resumeAddr e] at pc
  exact ⟨out,pc,restrictFootprint abi.2.1⟩

theorem TLSReply.bank (e : Loaded load a) (k : Transfer a s) (r : TLSReply a s t) :
    Bank a (bytes a t) := by
  apply k.held.bank.keep e
  intro v slot
  have g := e.geometry
  have l := e.input.leases g
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have hit := Quic.HeapAlloc.Registered.offset_in g.stack slot.1 hi
  have addr := TlsAppend.offset_nat (subvalid g.stack slot.1) hi
  rw [←addr]
  exact r.output.outside l k.args.good g (fun inside => g.stateApart (by simp) _ inside hit)

theorem TLSReply.recordedData (e : Loaded load a) (k : Transfer a s) (r : TLSReply a s t) :
    Mirror a.b.extent (view (bytes a t) a.b.state) (recorded a.x) := by
  obtain ⟨v⟩ := e.input.valid
  exact r.output.mirror (e.input.leases e.geometry) e.geometry k.args
    (sourceMirror e.geometry e.input k.frame.2)
    (by rw [e.input.size];exact v.fits)

end Quic.CryptoOut.RISCV64
