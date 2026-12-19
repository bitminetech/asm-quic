import Proofs.QuicCryptoOutX86Trace
import Proofs.QuicCryptoOutRecorded
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 600000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


attribute [local irreducible] Input.used HeapAlloc.readLE

variable {es : List TlsAppend.Access}

structure TLSReply (a : Invocation os) (s t : Cpu) : Prop where
  output : Appended os.profile a.b a.x (bytes s.mem) (bytes t.mem)
  pc : t.rip = a.b.entry + 179
  live : t.ms = none
  sp : t.regs.rsp = TlsAppend.atOffset s.regs.rsp 8
  core : {t with
    regs := {t.regs with rax := s.regs.rax, rcx := s.regs.rcx, rsi := s.regs.rsi, r8 := s.regs.r8
                         r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, rsp := s.regs.rsp}
    rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} = s
  df : t.flags.df = s.flags.df

theorem Transfer.post (e : Loaded load a) (k : Transfer a s) (w : appendWitness a s t es) :
    TLSReply a s t := by
  have l := e.input.leases e.geometry
  have valid : (Region.mk (a.b.tls a.x) 8).Valid := subvalid e.geometry.state l.count
  obtain ⟨h,u,run,rfl⟩ := w
  obtain ⟨abi,out⟩ := appendedOfRun (p := os.profile) (b := a.b) (x := a.x)
    (m := bytes s.mem) (n := bytes u.cpu.mem) (Quic.TlsAppend.X86_64.registered (tlsOS os)) (coverage_checked os).2
    (l := (tlsLoad os a.calls.append)) (s := guest a s) (t := u) (es := es)
    h run (k.key e) k.args.good
    (Quic.StreamAdvance.X86_64.bytes_address s.mem)
    (Quic.StreamAdvance.X86_64.bytes_address u.cpu.mem)
    (read_word u.cpu.mem (a.b.tls a.x) valid)
  have pc : u.cpu.rip = TlsAppend.continuation (tlsLoad os a.calls.append) := abi.1
  rw [Transfer.resumeAddr e] at pc
  have fr : Quic.TlsAppend.X86_64.frame (guest a s) u := abi.2.2.2
  refine ⟨out,?_,abi.2.1,abi.2.2.1,fr.1,fr.2.1⟩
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

end Quic.CryptoOut.X86_64
