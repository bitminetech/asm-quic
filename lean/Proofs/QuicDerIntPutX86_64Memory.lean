import Proofs.QuicDerIntPutX86_64Scan

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem readByteWrite (m : Mem) (p a : Address) (v : Address) :
    (m.writeSize .b p v).read a = if a = p then v.setWidth 8 else m.read a := by
  by_cases e : a = p
  · subst a; simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read, Mem.write]
  · simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_ne, e]

theorem storeOther (m : Mem) (p a v : Address) (n : Nat)
    (outside : ∀ i < n, a ≠ address p i) : (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa [address_zero] using outside 0 (by omega))]
    intro i hi
    have e : address (p + 1) i = address p (i + 1) := by
      simp [address, BitVec.ofNat_add]; ac_rfl
    rw [e]
    exact outside (i+1) (by omega)

theorem agreeReadN (m t : Mem) (p : Address) (n : Nat)
    (h : ∀ i < n, t.read (address p i) = m.read (address p i)) : t.readN p n = m.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : t.read p = m.read p := by simpa [address_zero] using h 0 (by omega)
    have tail : t.readN (p+1#64) n = m.readN (p+1#64) n := by
      apply ih
      intro i hi
      have e : address (p + 1#64) i = address p (i + 1) := by
        simp [address, BitVec.ofNat_add]; ac_rfl
      rw [e]
      exact h _ (by omega)
    simp [Mem.readN, first, tail]

def ByteFrame (allowed : Address → Prop) (m t : Mem) : Prop :=
  ∀ a, ¬allowed a → t.read a = m.read a

theorem ByteFrame.refl {allowed : Address → Prop} (m : Mem) : ByteFrame allowed m m := fun _ _ => rfl

theorem ByteFrame.trans {allowed : Address → Prop} {m t u : Mem}
    (mt : ByteFrame allowed m t) (tu : ByteFrame allowed t u) : ByteFrame allowed m u :=
  fun a h => (tu a h).trans (mt a h)

theorem ByteFrame.byte {allowed : Address → Prop} {m : Mem} {p v : Address}
    (h : allowed p) : ByteFrame allowed m (m.writeSize .b p v) := by
  intro a ha
  have apart : a ≠ p := fun eq => ha (eq ▸ h)
  rw [readByteWrite, if_neg apart]

theorem ByteFrame.word {allowed : Address → Prop} {m : Mem} {p v : Address}
    (h : ∀ i < 8, allowed (address p i)) : ByteFrame allowed m (m.writeSize .q p v) :=
  fun _ ha => storeOther _ _ _ _ 8 (fun i hi eq => ha (eq ▸ h i hi))

def Outputs (p : Public) (a : Address) : Prop :=
  (region p.dst 35).Contains a ∨ (region p.written 8).Contains a

theorem ByteFrame.image {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (Outputs (key (os := os) l g.cpu)) g.cpu.mem m) :
    HasImage l.actualEntry m := by
  let p := key (os := os) l g.cpu
  have gc : (region p.entry 95).Valid := by cases os <;> exact entry.geometry.codeValid
  intro i hi
  have b : i < 95 := hi
  rw [frame _ ?_]
  · exact entry.image i hi
  intro out
  have c : (region p.entry 95).Contains (address l.actualEntry i) := contains_address gc b
  rcases out with d | w
  · cases os <;> exact entry.geometry.destinationImage _ d c
  · cases os <;> exact entry.geometry.writtenImage _ w c

theorem ByteFrame.input {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (Outputs (key (os := os) l g.cpu)) g.cpu.mem m)
    (i : Nat) (hi : i < 32) :
    m.read (address g.cpu.regs.rdi i) = g.cpu.mem.read (address g.cpu.regs.rdi i) := by
  apply frame
  intro h
  have hsrc := contains_address entry.geometry.sourceValid hi
  exact h.elim (fun d => entry.geometry.destinationSource _ d hsrc)
    (fun w => entry.geometry.writtenSource _ w hsrc)

theorem ByteFrame.stack {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (Outputs (key (os := os) l g.cpu)) g.cpu.mem m) :
    m.readSize .q g.cpu.regs.rsp = callReturn l := by
  rw [← entry.returnWord]
  apply agreeReadN
  intro i hi
  apply frame
  intro h
  have hs : (region g.cpu.regs.rsp 8).Valid := by cases os <;> exact entry.geometry.stackValid
  have hstack := contains_address hs hi
  rcases h with d | w
  · cases os <;> exact entry.geometry.destinationStack _ d hstack
  · cases os <;> exact entry.geometry.writtenStack _ w hstack

end Quic.DerIntPut.X86_64
