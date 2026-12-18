import Proofs.QuicDerTimeARM64Ready

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def headerLog (b : Buffers) : List Event :=
  [⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[(.read,b.tlv,8)]⟩,
   ⟨b.entry + 36,4,[(.read,b.tlv+8,16)]⟩,
   ⟨b.entry + 40,4,[]⟩,
   ⟨b.entry + 44,4,[]⟩]

theorem header (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (headerLog a.b) s t ∧ Header a t := by
  have p := c.atPC
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨view,spill⟩ := h.done
  have bank : Bank a (bytes s.mem) := ⟨view,spill,by cases os <;> simp [Quic.DerDigits.ARM64.OS.profile,Profile.stack]⟩
  have base : reg s 0 = a.b.base := (c.kept 0 (by decide)).trans e.base
  have tlv : reg s 1 = a.b.tlv := (c.kept 1 (by decide)).trans e.tlv
  have out : reg s 2 = a.b.output := (c.kept 2 (by decide)).trans e.output
  obtain ⟨h0,h1,h2⟩ := tlvCells e
  obtain ⟨w0,w1,w2⟩ := bank.view.header e.geometry e.source
  have v0 : s.mem.read64 (a.b.tlv) = BitVec.ofNat 64 a.input.tag.toNat :=
    (read_word _ _ (subvalid e.geometry.event h0)).trans w0
  have v1 : s.mem.read64 (a.b.tlv+8) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid e.geometry.event h1)).trans w1
  have v2 : s.mem.read64 (a.b.tlv+16) = BitVec.ofNat 64 (a.b.start+a.input.content.length) :=
    (read_word _ _ (subvalid e.geometry.event h2)).trans w2
  have addr0 : reg s 1+0 = a.b.tlv := by rw [tlv];exact BitVec.add_zero _
  have addr2 : reg s 1+8+8 = a.b.tlv+16 := by rw [tlv,BitVec.add_assoc];rfl
  let u8 := opaa0203f8 s
  have r7 := site7 e p
  have p8 : At a u8 32 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u9 := opf9400037 u8
  have r8 := site8 e p8
    (Framed.read e p.frame _ _ (.inl (by change inside a.b.input (reg s 1+0) 8; rw [addr0]; exact h0)))
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opa940a829 u9
  have r9 := site9 e p9
    (Framed.read e p.frame _ _ (.inl (by change inside a.b.input (reg s 1+8) 8; rw [tlv];exact h1)))
    (Framed.read e p.frame _ _ (.inl (by change inside a.b.input (reg s 1+8+8) 8; rw [addr2];exact h2)))
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op8b090013 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := opcb09014a u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have run := r7.append (r8.append (r9.append (r10.append (r11))))
  refine ⟨u12,?_,⟨p12,c.sp,bank,out,c.vector,c.thread,c.fpsr,c.kept 18 (by decide)⟩,?_,?_,?_⟩
  · simp only [observe,List.cons_append,List.nil_append] at run
    have l : reg u8 1 = a.b.tlv := tlv
    have r : reg u9 1 = a.b.tlv := tlv
    rw [l,r] at run
    exact run
  · change reg s 0 + s.mem.read64 (reg s 1+8) = _
    rw [base,tlv,v1]; rfl
  · change s.mem.read64 (reg s 1+0#64) = _
    rw [tlv,BitVec.add_zero,v0]
  · change s.mem.read64 (reg s 1 + 8 + 8) - s.mem.read64 (reg s 1+8) = _
    rw [addr2,tlv,v1,v2,BitVec.ofNat_add]
    bv_omega

end Quic.DerTime.ARM64
