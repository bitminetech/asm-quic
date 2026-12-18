import Proofs.QuicDerTimeX86Ready

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def headerLog (b : Buffers) : List Event :=
  [⟨b.entry + 19,3,[(.read,b.tlv,8)]⟩,
   ⟨b.entry + 22,4,[(.read,b.tlv+8,8)]⟩,
   ⟨b.entry + 26,4,[(.read,b.tlv+16,8)]⟩,
   ⟨b.entry + 30,4,[]⟩,
   ⟨b.entry + 34,3,[]⟩]

theorem header (e : Loaded load a) (c : Prepared a s) :
    ∃ t, Runs a (headerLog a.b) s t ∧ Header a t := by
  have p := c.active.atPC
  have bank := c.active.bank
  have base := c.base
  have tlv := c.tlv
  obtain ⟨h0,h1,h2⟩ := tlvCells e
  obtain ⟨w0,w1,w2⟩ := bank.view.header e.geometry e.source
  have v0 : s.mem.readSize .q (a.b.tlv) = BitVec.ofNat 64 a.input.tag.toNat :=
    (read_word _ _ (subvalid e.geometry.event h0)).trans w0
  have v1 : s.mem.readSize .q (a.b.tlv+8) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid e.geometry.event h1)).trans w1
  have v2 : s.mem.readSize .q (a.b.tlv+16) = BitVec.ofNat 64 (a.b.start+a.input.content.length) :=
    (read_word _ _ (subvalid e.geometry.event h2)).trans w2
  let u9 := op4c8b2e s
  have r8 := site8 e p
  have p9 : At a u9 22 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u10 := op488b4608 u9
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op488b5610 u10
  have r10 := site10 e p10
  have p11 : At a u11 30 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op488d1c07 u11
  have r11 := site11 e p11
  have p12 : At a u12 34 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op4829c2 u12
  have r12 := site12 e p12
  have p13 : At a u13 37 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.rip + 3 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have run := r8.append (r9.append (r10.append (r11.append (r12))))
  refine ⟨u13,?_,⟨p13,c.active.stack,bank,c.active.ambient⟩,?_,?_,?_⟩
  · have l : u9.regs.rsi = a.b.tlv := tlv
    have r : u10.regs.rsi = a.b.tlv := tlv
    simp only [observe,List.cons_append,List.nil_append,p.pc,p9.pc,p10.pc,p11.pc,p12.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,tlv,l,r] at run
    exact run
  · change s.regs.rdi + s.mem.readSize .q (s.regs.rsi+8) = _
    rw [base,tlv,v1]; rfl
  · change s.mem.readSize .q (s.regs.rsi+0#64) = _
    rw [tlv,BitVec.add_zero,v0]
  · change s.mem.readSize .q (s.regs.rsi+16) - s.mem.readSize .q (s.regs.rsi+8) = _
    rw [tlv,v1,v2,BitVec.ofNat_add]
    bv_omega

end Quic.DerTime.X86_64
