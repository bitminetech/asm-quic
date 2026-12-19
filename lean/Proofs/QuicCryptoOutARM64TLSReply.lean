import Proofs.QuicCryptoOutARM64Trace
import Proofs.QuicCryptoOutRecorded
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 600000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


attribute [local irreducible] Input.used HeapAlloc.readLE

variable {es : List TlsAppend.Access}

structure TLSReply (a : Invocation os) (s t : State) : Prop where
  output : Appended os.profile a.b a.x (bytes s.mem) (bytes t.mem)
  pc : t.pc = a.b.entry + 176
  live : t.status = .Running
  sp : t.sp = s.sp
  regs : ∀ r : BitVec 5, 7 < r.toNat → t.regs.read r = s.regs.read r
  core : {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s
  perm : t.mem.perm = s.mem.perm
  readable : ∀ v w, s.mem.canRead v w = true → t.mem.canRead v w = true

theorem Transfer.post (e : Loaded load a) (k : Transfer a s) (w : appendWitness a s t es) :
    TLSReply a s t := by
  have l := e.input.leases e.geometry
  have valid : (Region.mk (a.b.tls a.x) 8).Valid := subvalid e.geometry.state l.count
  obtain ⟨h,u,run,rfl⟩ := w
  obtain ⟨abi,out⟩ := appendedOfRun (p := os.profile) (b := a.b) (x := a.x)
    (m := bytes s.mem) (n := bytes u.cpu.mem) (Quic.TlsAppend.ARM64.registered (tlsOS os)) (coverage_checked os).2
    (l := (tlsLoad os a.calls.append)) (s := guest a s) (t := u) (es := es)
    h run (k.key e) k.args.good
    (Quic.StreamAdvance.ARM64.bytes_address s.mem)
    (Quic.StreamAdvance.ARM64.bytes_address u.cpu.mem)
    (read_word u.cpu.mem (a.b.tls a.x) valid)
  have pc : u.cpu.pc = TlsAppend.continuation (tlsLoad os a.calls.append) := abi.1
  rw [Transfer.resumeAddr e] at pc
  have fr : Quic.TlsAppend.ARM64.frame (guest a s) u := abi.2.2.2
  refine ⟨out,?_,abi.2.1,abi.2.2.1,fr.1,fr.2.1,fr.2.2.1,Quic.TlsAppend.ARM64.alignedReadable h run⟩
  cases os <;> exact pc

theorem TLSReply.bank (e : Loaded load a) (k : Transfer a s) (r : TLSReply a s t) :
    Bank a (bytes t.mem) := by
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
    Mirror a.b.extent (view (bytes t.mem) a.b.state) (recorded a.x) := by
  obtain ⟨v⟩ := e.input.valid
  exact r.output.mirror (e.input.leases e.geometry) e.geometry k.args
    (sourceMirror e.geometry e.input k.frame.outside)
    (by rw [e.input.size];exact v.fits)

end Quic.CryptoOut.ARM64
