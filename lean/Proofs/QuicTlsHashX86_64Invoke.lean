import Proofs.QuicTlsHashX86_64Prologue

namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile}
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

def withGap (link : LinkProfile) (s : Cpu) : Cpu :=
  let p := afterPush link s 6
  { p with regs := {p.regs with rsp := s.regs.rsp - 88}
           flags := Flags.sub .q p.regs.rsp 40 p.flags
           rip := s.rip + 14 }

def withOutput (link : LinkProfile) (s : Cpu) : Cpu :=
  let p := withGap link s
  { p with regs := {p.regs with rsi := s.regs.rdi + 616}, rip := s.rip + 21 }

def prepared (link : LinkProfile) (s : Cpu) : Cpu :=
  let p := withOutput link s
  { p with regs := {p.regs with rdi := s.regs.rdi + 704}, rip := s.rip + 28 }

def callMemory (s : Cpu) : Mem := (spills s 6).writeSize .q (spillAddress s 12) (s.rip + 33)

def entered (link : LinkProfile) (s : Cpu) : Cpu :=
  let p := prepared link s
  { p with regs := {p.regs with rsp := spillAddress s 12}
           mem := callMemory s
           rip := target link s.rip }

theorem call_memory_outside {base : Val} {s : Cpu} (e : EntryConditions link base s) {a : Val}
    (sep : outside a (s.regs.rsp.toNat - 96) 96) : (callMemory s).read a = s.mem.read a := by
  unfold callMemory
  rw [write_spill_outside e _ _ _ (by decide) (by decide) sep]
  exact spills_outside e 6 (by decide) sep

private theorem stack_gap (s : Cpu) (live : s.ms = none) :
    step (instructions link)[6]!.2 (afterPush link s 6) = withGap link s := by
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ _ = _
  rw [immediate_sub (afterPush link s 6) .rsp 40 4 live]
  simp [withGap, afterPush, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    spillAddress, BitVec.sub_sub, BitVec.add_assoc]
  rfl

private theorem output_address (s : Cpu) (live : s.ms = none) :
    step (instructions link)[7]!.2 (withGap link s) = withOutput link s := by
  change step ⟨.lea .q .rsi { base := some .rdi, disp := 616 }, 7⟩ _ = _
  rw [lea_rdi (withGap link s) .rsi 616 live]
  simp [withOutput, withGap, afterPush, Cpu.setReg, Cpu.setRip, Regs.set, BitVec.add_assoc]

private theorem input_address (s : Cpu) (live : s.ms = none) :
    step (instructions link)[8]!.2 (withOutput link s) = prepared link s := by
  change step ⟨.lea .q .rdi { base := some .rdi, disp := 704 }, 7⟩ _ = _
  rw [lea_rdi (withOutput link s) .rdi 704 live]
  simp [prepared, withOutput, withGap, afterPush, Cpu.setReg, Cpu.setRip, Regs.set, BitVec.add_assoc]

private theorem invoke (s : Cpu) (live : s.ms = none) (can : canonical (target link s.rip) = true) :
    step (instructions link)[9]!.2 (prepared link s) = entered link s := by
  change step ⟨.call (.rel (callDisplacement link)), 5⟩ _ = _
  have resume : (prepared link s).rip + 5#64 = s.rip + 33 := by simp [prepared, BitVec.add_assoc]
  rw [call_effect (prepared link s) (callDisplacement link) live (by rw [resume]; exact can), resume]
  simp [entered, prepared, withOutput, withGap, afterPush, Cpu.push, Cpu.writeMem, Cpu.setReg,
    Cpu.setRip, Regs.set, Regs.get, callMemory, spillAddress, BitVec.sub_sub, target]

theorem call_steps {base : Val} {s : Cpu} (e : EntryConditions link base s) :
    Replay link base (afterPush link s 6) 1 (withGap link s) ∧
    Replay link base (withGap link s) 1 (withOutput link s) ∧
    Replay link base (withOutput link s) 1 (prepared link s) ∧
    Replay link base (prepared link s) 1 (entered link s) := by
  have can : canonical (target link s.rip) = true := by rw [e.pc]; exact e.targetCanonical
  have imageAfter := afterPush_image e 6 (by decide)
  have h1 := replay_at link base (afterPush link s 6) 6 e.running imageAfter (by
    change s.rip + 10 = base + 10
    rw [e.pc])
  have h2 := replay_at link base (withGap link s) 7 e.running imageAfter (by
    change s.rip + 14 = base + 14
    rw [e.pc])
  have h3 := replay_at link base (withOutput link s) 8 e.running imageAfter (by
    change s.rip + 21 = base + 21
    rw [e.pc])
  have h4 := replay_at link base (prepared link s) 9 e.running imageAfter (by
    change s.rip + 28 = base + 28
    rw [e.pc])
  change Replay link base (afterPush link s 6) 1 (step (instructions link)[6]!.2 (afterPush link s 6)) at h1
  rw [stack_gap s e.running] at h1
  change Replay link base (withGap link s) 1 (step (instructions link)[7]!.2 (withGap link s)) at h2
  rw [output_address s e.running] at h2
  change Replay link base (withOutput link s) 1 (step (instructions link)[8]!.2 (withOutput link s)) at h3
  rw [input_address s e.running] at h3
  change Replay link base (prepared link s) 1 (step (instructions link)[9]!.2 (prepared link s)) at h4
  rw [invoke s e.running can] at h4
  exact ⟨h1, h2, h3, h4⟩

theorem replay_to_callee {base : Val} {s : Cpu} (e : EntryConditions link base s) :
    Replay link base s 10 (entered link s) := by
  obtain ⟨h1, h2, h3, h4⟩ := call_steps e
  exact ((((pushes e 6 (by decide)).trans h1).trans h2).trans h3).trans h4

theorem transcript_before_callee {base : Val} {s : Cpu} (e : EntryConditions link base s)
    (i : Nat) (hi : i < 7464) :
    (entered link s).mem.read (s.regs.rdi + 704 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rdi + 704 + BitVec.ofNat 64 i) := by
  have extent := e.layout.2.2.2.2.2.1
  have sep := e.transcriptSeparate
  have lower := e.stackLower
  change (callMemory s).read _ = _
  apply call_memory_outside e
  unfold outside
  rw [offset_nat _ _ (by omega)]
  omega

private theorem header_read {base : Val} {s : Cpu} (e : EntryConditions link base s) (off : Nat) (ho : off ≤ 16) :
    (entered link s).mem.readSize .q (s.regs.rdi + 704 + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + 704 + BitVec.ofNat 64 off) := by
  apply read_word_unchanged
  intro i hi
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using transcript_before_callee e (off+i) (by omega)

theorem entered_layout {base : Val} {s : Cpu} (e : EntryConditions link base s) : ShaEntry (entered link s) := by
  have rsp := spill_nat e (n := 12) (by decide)
  have lower := e.stackLower
  have align := e.stackAlign
  have ps := e.transcriptSeparate
  have qs := e.digestSeparate
  have h0 : (entered link s).mem.readSize .q (s.regs.rdi + 704) = s.mem.readSize .q (s.regs.rdi + 704) := by
    apply read_word_unchanged
    intro i hi
    exact transcript_before_callee e i (by omega)
  have h8 : (entered link s).mem.readSize .q (s.regs.rdi + 704 + 8) =
      s.mem.readSize .q (s.regs.rdi + 704 + 8) := header_read e 8 (by decide)
  have h16 : (entered link s).mem.readSize .q (s.regs.rdi + 704 + 16) =
      s.mem.readSize .q (s.regs.rdi + 704 + 16) := header_read e 16 (by decide)
  have layout := e.layout
  have layout' : tlsLayout (entered link s).mem (s.regs.rdi + 704) (s.regs.rdi + 616) := by
    unfold tlsLayout
    rw [h0, h8, h16]
    exact layout
  have sp : (entered link s).regs.rsp.toNat = s.regs.rsp.toNat - 96 := rsp
  unfold ShaEntry
  change tlsLayout (entered link s).mem (s.regs.rdi + 704) (s.regs.rdi + 616) ∧ _
  refine ⟨layout', e.running, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sp, show (entered link s).regs.rdi = s.regs.rdi + 704 from rfl,
      show (entered link s).regs.rsi = s.regs.rdi + 616 from rfl]
    omega

theorem digest_before_callee {base : Val} {s : Cpu} (e : EntryConditions link base s) :
    digest (entered link s).mem (s.regs.rdi + 704) = digest s.mem (s.regs.rdi + 704) := by
  have count : (entered link s).mem.readSize .q (s.regs.rdi + 704 + 16) =
      s.mem.readSize .q (s.regs.rdi + 704 + 16) := header_read e 16 (by decide)
  unfold digest
  rw [count]
  apply congrArg (fun bytes : List UInt8 => EthLib.Cryptography.Hash.Sha256.hash32 bytes.toByteArray)
  apply bytes_agree
  intro i hi
  have bound := e.layout.2.2.2.2.1
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using transcript_before_callee e (24+i) (by omega)

theorem callee_return_slot (s : Cpu) :
    continuation (entered link s) = s.rip + 33 := by
  exact read_write_word (spills s 6) (spillAddress s 12) (s.rip + 33)

end Quic.TlsHash.X86_64
