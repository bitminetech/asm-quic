import Proofs.QuicOnClientHelloRISCV64OctetFirst

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

theorem childBase (e : Loaded l a) (k : ByteField) :
    a.b.child .rd8 = (a.calls (decoderSite k)).actualEntry := by
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .rd8 by cases k <;> rfl] at child
  exact child

theorem executeByte (e : Loaded l a) (rest : Children RAMMachine) (k : ByteField)
    (c : Quic.Rd8.RISCV64.Context) (cert : Quic.Rd8.RISCV64.LoadedEntry (a.calls (decoderSite k)) ⟨c,s⟩)
    (mapped : c.map = mapping a s) (footprint : c.footprint = a.footprint)
    (physical : c.physical = a.physical c.p.output)
    (input : c.p.input = slot .linuxRV a.b 0) (capacity : c.p.count = slot .linuxRV a.b 8)
    (output : c.p.output = slot .linuxRV a.b 16)
    (size : Quic.Rd8.RISCV64.available c = 1)
    (returning : c.p.target = resume k a.b) :
    ∃ t, Route engine .linuxRV a.b (Quic.OnClientHello.RISCV64.decodedChildren a (decodedChildren a rest))
      [.nested .rd8 (.inr (.inl (wordLog a.b)))] s t ∧
      t.regs.get? .PC = some (resume k a.b) ∧ Quic.Rd8.RISCV64.NormalReturn c t ∧
      t.mem = Quic.Rd8.RISCV64.referenceMemory c ∧ RetainsRegs s t := by
  have base : c.p.base = a.b.child .rd8 := cert.atEntry.trans (childBase e k).symm
  have initial : c.p.entry = s := cert.initial.symm
  have pc : s.regs.get? .PC = some (a.b.child .rd8) := by rw [← initial,← base,c.pc]
  have ra : s.regs.get? .x1 = some (resume k a.b) := by rw [← initial,← returning,c.ra]
  have trace : Quic.Rd8.RISCV64.expectedTrace c = wordLog a.b := by
    rw [Quic.Rd8.RISCV64.expectedTrace,base,input,capacity,output,size]
    rfl
  obtain ⟨t,fetch,mem,ret,bound,kept⟩ := Quic.Rd8.RISCV64.replayCase c (Classical.em _)
  rw [trace] at fetch bound
  rw [initial] at fetch kept
  have run := fetch
  rw [base] at run
  have done := ret.1.trans (congrArg some returning)
  have before := beforeReturn e k
  have jump : decoderReturn a s t := ⟨_,ra,_,run,before,done⟩
  have unique : ∀ u, decoderReturn a s u → t = u := by
    rintro u ⟨target,link,log,steps,away,exit⟩
    cases Option.some.inj (ra.symm.trans link)
    exact firstUnique run steps before away done exit
  have witness : decoderWitness a s t (wordLog a.b) := by
    have kind : (callSite (decoderSite k)).kind = .rd8 := by cases k <;> rfl
    exact ⟨decoderSite k,kind,c,initial,mapped,footprint,physical,cert,trace.symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .rd8 decoderPresent pc jump witness unique,done,ret,mem,kept⟩

end Quic.OnClientHello.RISCV64.Octet
