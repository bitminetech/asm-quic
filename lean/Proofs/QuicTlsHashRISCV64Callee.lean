import Proofs.QuicTlsHashRISCV64Invoke

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}

theorem entered_sp (p : Placement) (s : RAMMachine) (base : Address) :
    (entered (profile := profile) p s base).regs.get? .x2 = some (frameBase s) := by
  unfold entered prepared withOutput
  iterate 10 rw [read_put_other _ _ _ _ (by decide)]
  exact push_sp _ _ _ _

theorem entered_input (p : Placement) (s : RAMMachine) (base : Address) :
    (entered (profile := profile) p s base).regs.get? .x10 = some (tlsPointer s + 704) := by
  unfold entered prepared
  iterate 5 rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem entered_output (p : Placement) (s : RAMMachine) (base : Address) :
    (entered (profile := profile) p s base).regs.get? .x11 = some (tlsPointer s + 616) := by
  unfold entered prepared withOutput
  iterate 8 rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem entered_link (p : Placement) (s : RAMMachine) (base : Address) :
    (entered (profile := profile) p s base).regs.get? .x1 = some (base + 40) :=
  (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem entered_mem (p : Placement) (s : RAMMachine) (base : Address) :
    (entered (profile := profile) p s base).mem = (spillMemory p s 13).mem := push_mem _ _ _ _

theorem entered_writes (p : Placement) (s : RAMMachine) (base : Address) (i : Nat) :
    calleeWrites p (entered (profile := profile) p s base) i =
      (owns p (stackPointer s - 592) 480 i ∨ owns p (tlsPointer s + 616) 32 i) := by
  unfold calleeWrites stackPointer
  have sp := entered_sp (profile := profile) p s base
  unfold stackPointer at sp
  rw [sp, entered_output]
  change (owns p (frameBase s - 480) 480 i ∨ _) = _
  unfold frameBase
  rw [BitVec.sub_sub]
  rfl

theorem view_agrees {p : Placement} {s t : RAMMachine} {writes : Nat → Prop}
    (frame : Frame s t writes) (addr : Address) (apart : ¬ writes (p.physical addr).toNat) :
    (view p t).byteAt addr = (view p s).byteAt addr :=
  congrArg (fun v : Option (BitVec 8) => v.getD 0) (frame.2 _ apart)

theorem mapped_agrees {a b : LinuxMapping} (p : Address) (n : Nat)
    (same : ∀ i < n, a.byteAt (p + BitVec.ofNat 64 i) = b.byteAt (p + BitVec.ofNat 64 i)) :
    mappedBytes a p n = mappedBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h0 : a.byteAt p = b.byteAt p := by simpa using same 0 (by omega)
    cases n with
    | zero => exact h0
    | succ n =>
      simp only [mappedBytes, h0]
      rw [ih]
      intro j hj
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same _ (by omega)

theorem bytes_agree (p : Placement) (s t : RAMMachine) (addr : Address) (n : Nat)
    (same : ∀ i < n, (view p s).byteAt (addr + BitVec.ofNat 64 i) = (view p t).byteAt (addr + BitVec.ofNat 64 i)) :
    dataBytes p s addr n = dataBytes p t addr n := by
  unfold dataBytes
  apply List.map_congr_left
  intro i hi
  rw [same _ (List.mem_range.mp hi)]

private theorem transcript_byte {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (i : Nat) (hi : i < 7464) :
    (view p (entered (profile := profile) p s base)).byteAt (tlsPointer s + 704 + BitVec.ofNat 64 i) =
      (view p s).byteAt (tlsPointer s + 704 + BitVec.ofNat 64 i) :=
  view_agrees (prefix_allowed (entered_frame e)) _ (e.inputSeparate i hi)

private theorem header_read {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (off : Nat) (ho : off ≤ 16) :
    mappedBytes (view p (entered (profile := profile) p s base)) (tlsPointer s + 704 + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) (tlsPointer s + 704 + BitVec.ofNat 64 off) 8 := by
  apply mapped_agrees
  intro i hi
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using transcript_byte e (off + i) (by omega)

theorem entered_layout {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) : ShaEntry p (entered (profile := profile) p s base) := by
  let t := entered (profile := profile) p s base
  have h0 : mappedBytes (view p t) (tlsPointer s + 704) 8 =
      mappedBytes (view p s) (tlsPointer s + 704) 8 := by
    apply mapped_agrees
    intro i hi
    exact transcript_byte e i (by omega)
  have h8 : mappedBytes (view p t) (tlsPointer s + 704 + 8) 8 =
      mappedBytes (view p s) (tlsPointer s + 704 + 8) 8 := header_read e 8 (by decide)
  have h16 : mappedBytes (view p t) (tlsPointer s + 704 + 16) 8 =
      mappedBytes (view p s) (tlsPointer s + 704 + 16) 8 := header_read e 16 (by decide)
  have layout : TlsLayout p t (tlsPointer s + 704) (tlsPointer s + 616) := by
    unfold TlsLayout
    rw [h0, h8, h16]
    exact e.layout
  have sp : stackPointer t = frameBase s := by
    unfold stackPointer
    rw [entered_sp]
    rfl
  have baseStack : frameBase s - 480 = stackPointer s - 592 := by
    unfold frameBase
    rw [BitVec.sub_sub]
    rfl
  have align := e.stackAligned
  have lower := e.stackLower
  refine ⟨tlsPointer s + 704, tlsPointer s + 616, entered_input _ _ _, entered_output _ _ _, layout,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp]
    exact entered_sp _ _ _
  · rw [sp, stack_nat e]
    omega
  · rw [sp, stack_nat e]
    omega
  · rw [sp, baseStack]
    exact e.calleeStack
  · intro i hi
    rw [entered_writes]
    exact fun h => e.inputSeparate i hi (.inr h)
  · rw [sp, baseStack]
    exact e.digestSeparate

theorem digest_before_callee {p : Placement} {s : RAMMachine} {base : Address} (e : EntryConditions p profile base s) :
    digest p (entered (profile := profile) p s base) (tlsPointer s + 704) = digest p s (tlsPointer s + 704) := by
  have count : mappedBytes (view p (entered (profile := profile) p s base)) (tlsPointer s + 704 + 16) 8 =
      mappedBytes (view p s) (tlsPointer s + 704 + 16) 8 := header_read e 16 (by decide)
  unfold digest
  dsimp only
  rw [count]
  apply congrArg (fun bytes : List UInt8 => EthLib.Cryptography.Hash.Sha256.hash32 bytes.toByteArray)
  apply bytes_agree
  intro i hi
  have bound := e.layout.2.2.2.2.2.2.2.1
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using transcript_byte e (24 + i) (by omega)

theorem resumed_frame {p : Placement} {s t : RAMMachine} {base : Address} (e : EntryConditions p profile base s)
    (post : ShaReturn p (entered (profile := profile) p s base) t) : Frame s t (allowedWrites p s) := by
  refine frame_trans (prefix_allowed (entered_frame e)) (frame_weaken post.2.2.2.2.2 ?_)
  intro i h
  rw [entered_writes] at h
  exact .inr h

theorem saved_byte_after_callee {p : Placement} {s t : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (post : ShaReturn p (entered (profile := profile) p s base) t) (i : Nat) (hi : i < 112) :
    t.mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]? =
      (spillMemory p s 13).mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]? := by
  rw [← entered_mem p s base]
  apply post.2.2.2.2.2.2
  rw [entered_writes]
  intro h
  exact h.elim (e.savedSeparate i hi).1 (e.savedSeparate i hi).2

end Quic.TlsHash.RISCV64
