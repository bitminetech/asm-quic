import Proofs.QuicAssignIDsARM64Steps

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

@[simp] theorem reg_setPC (s : Machine) (pc : Address) (n : BitVec 5) :
    reg (s.setPC pc) n = reg s n := rfl

@[simp] theorem reg_advanceTo (s : Machine) (base : Address) (i : Nat) (n : BitVec 5) :
    reg (advanceTo base i s) n = reg s n := rfl

def put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) : Machine :=
  advanceTo base i (s.writeReg64 (g r) value)

@[simp] theorem reg_put {s : Machine} {base : Address} {i : Nat} {r : BitVec 5}
    {value : Word} (ok : r ≠ 31#5) : reg (put base i s r value) r = value :=
  readReg_writeSame ok

@[simp] theorem reg_put_other {s : Machine} {base : Address} {i : Nat} {r q : BitVec 5}
    {value : Word} (h : q ≠ r) : reg (put base i s r value) q = reg s q :=
  readReg_writeOther h

@[simp] theorem mem_put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) :
    (put base i s r value).mem = s.mem := rfl

@[simp] theorem pc_put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) :
    (put base i s r value).pc = site base i := rfl

theorem Ready.put {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) (r : BitVec 5) (v : Word) : Ready base stop (put base i s r v) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem Ready.advanceTo {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) : Ready base stop (advanceTo base i s) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem readyEntry {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) : Ready l.actualEntry (returnPC l) s.machine := by
  refine ⟨h.image, h.running, ?_⟩
  intro i eq
  have hf : Fits (codeRegion os.profile (key (os := os) l s)) l.actualEntry (fetchExtent os.profile) :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have bound : 4 * i.val < fetchExtent os.profile := by
    have hi : i.val < 29 := i.isLt
    cases os <;> change 4 * i.val < 116 <;> omega
  have inside := containsByte hf h.geometry.validCode bound
  apply h.geometry.resume
  change (codeRegion os.profile (key (os := os) l s)).Contains (returnPC l)
  rw [← eq]
  exact inside

def setupTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 0 b.offset, idle base 1, readAt base 2 (address b.state streamTableOffset),
    idle base 3, readAt base 4 b.openedWord, readAt base 5 (address b.conn peerLimitOffset), idle base 6]

structure RunRegisters (s : Machine) (b : Layout) (opened : Nat) (limit : Nat) : Prop where
  conn : reg s 1 = b.conn
  table : reg s 2 = address b.state b.streamOffset
  count : reg s 3 = BitVec.ofNat 64 opened
  limit : reg s 4 = BitVec.ofNat 64 limit
  stride : reg s 5 = 352

theorem setup {os : OS} {l : Quic.Put24.Contract.Load os.profile} {call : Guest}
    (h : Loaded os l call) :
    ∃ t, Walk l.actualEntry (returnPC l) (setupTrace l.actualEntry call.layout) call.machine t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 7 ∧
      t.mem = call.machine.mem ∧ RunRegisters t call.layout call.input.opened call.input.peerLimit.val ∧
      preserved call.machine t := by
  let s := call.machine
  let b := call.layout
  let base := l.actualEntry
  let stop := returnPC l
  let s1 := put base 1 s 1 (BitVec.ofNat 64 b.connOffset)
  let s2 := put base 2 s1 1 b.conn
  let s3 := put base 3 s2 2 (BitVec.ofNat 64 b.streamOffset)
  let s4 := put base 4 s3 2 (address b.state b.streamOffset)
  let s5 := put base 5 s4 3 (BitVec.ofNat 64 call.input.opened)
  let s6 := put base 6 s5 4 (BitVec.ofNat 64 call.input.peerLimit.val)
  let t := put base 7 s6 5 352
  have ready : Ready base stop s := readyEntry h
  have baseReg : reg s 0 = b.state := h.argState
  have locReg : reg s 1 = b.offset := h.argLocator
  have pc0 : s.pc = site base 0 := by simpa [site, address, base] using h.pc
  have read {a : Address} (aIn : a ∈ readAddresses (key (os := os) l call)) :
      s.mem.canRead a 8 = true := h.readable a aIn
  have r0 := stepLoad (d := 1) (r := 1) (off := 0) (i := 0) (by decide) rfl ready pc0
    (by rw [locReg, show b.offset + (0 : Word) = b.offset by simp]; exact read (by simp [key, publicKey, readAddresses, b]))
  have p0 : Walk base stop [readAt base 0 b.offset] s s1 := by
    have word : readWord s 1 0 = BitVec.ofNat 64 b.connOffset := by
      unfold readWord
      rw [locReg, show b.offset + (0 : Word) = b.offset by simp]
      exact h.layout.locatorWord
    rw [locReg, show b.offset + (0 : Word) = b.offset by simp, word] at r0
    exact r0
  have ready1 : Ready base stop s1 := ready.put 1 1 _
  have r1 := stepAdd (d := 1) (a := 0) (b := 1) (i := 1) (by decide) rfl
    ready1 (pc_put ..)
  have p1 : Walk base stop [idle base 1] s1 s2 := by
    have val : reg s1 0 + reg s1 1 = b.conn := by
      simpa [s1, baseReg, Layout.conn, address]
    rw [val] at r1
    exact r1
  have ready2 : Ready base stop s2 := ready1.put 2 1 _
  have pc2 : s2.pc = site base 2 := rfl
  have arg2 : reg s2 0 = b.state := by
    change reg s2 0#5 = b.state
    simpa [s2, s1] using baseReg
  have r2 := stepLoad (d := 2) (r := 0) (off := 928) (i := 2) (by decide) rfl ready2 pc2
    (by rw [arg2]; exact read (by simp [key, publicKey, readAddresses, b, address, streamTableOffset]))
  have p2 : Walk base stop [readAt base 2 (address b.state streamTableOffset)] s2 s3 := by
    have word : readWord s2 0 928 = BitVec.ofNat 64 b.streamOffset := by
      unfold readWord
      rw [arg2]
      exact h.layout.streamTableWord
    simpa only [arg2, word] using r2
  have ready3 : Ready base stop s3 := ready2.put 3 2 _
  have r3 := stepAdd (d := 2) (a := 0) (b := 2) (i := 3) (by decide) rfl
    ready3 (pc_put ..)
  have p3 : Walk base stop [idle base 3] s3 s4 := by
    have val : reg s3 0 + reg s3 2 = address b.state b.streamOffset := by
      change reg s3 0#5 + reg s3 2#5 = _
      simpa [s3, address] using congrArg (fun x => x + BitVec.ofNat 64 b.streamOffset) arg2
    rw [val] at r3
    exact r3
  have ready4 : Ready base stop s4 := ready3.put 4 2 _
  have conn4 : reg s4 1 = b.conn := by simp [s4, s3, s2]
  have r4 := stepLoad (d := 3) (r := 1) (off := 2152) (i := 4) (by decide) rfl ready4
    (pc_put ..) (by rw [conn4]; exact read (by simp [key, publicKey, readAddresses, b, Layout.openedWord, address, openedOffset]))
  have p4 : Walk base stop [readAt base 4 b.openedWord] s4 s5 := by
    have word : readWord s4 1 2152 = BitVec.ofNat 64 call.input.opened := by
      simpa [readWord, conn4, s4, s3, s2, s1, b, s, Layout.openedWord, address, openedOffset] using h.layout.countWord
    simpa only [conn4, word] using r4
  have ready5 : Ready base stop s5 := ready4.put 5 3 _
  have conn5 : reg s5 1 = b.conn := by simpa [s5] using conn4
  have r5 := stepLoad (d := 4) (r := 1) (off := 2080) (i := 5) (by decide) rfl ready5
    (pc_put ..) (by rw [conn5]; exact read (by simp [key, publicKey, readAddresses, b, address, peerLimitOffset]))
  have p5 : Walk base stop [readAt base 5 (address b.conn peerLimitOffset)] s5 s6 := by
    have word : readWord s5 1 2080 = BitVec.ofNat 64 call.input.peerLimit.val := by
      simpa [readWord, conn5, s5, s4, s3, s2, s1, b, s, address, peerLimitOffset] using h.layout.peerLimitWord
    simpa only [conn5, word] using r5
  have ready6 : Ready base stop s6 := ready5.put 6 4 _
  have p6 : Walk base stop [idle base 6] s6 t :=
    stepImm (d := 5) (v := 352) (i := 6) (by decide) rfl ready6 (pc_put ..)
  refine ⟨t, p0.append (p1.append (p2.append (p3.append (p4.append (p5.append p6))))),
    ready6.put 7 5 _, rfl, rfl, ?_, ?_⟩
  · constructor <;> simp [t, s6, s5, s4, s3, s2, b]
  · refine ⟨?_, rfl⟩
    intro q hq
    have neq (i : Nat) (small : i ≤ 9) : q ≠ BitVec.ofNat 5 i := by
      intro eq
      subst q
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^5 by omega)] at hq
      omega
    simp [t, s6, s5, s4, s3, s2, s1, put, advanceTo, State.setPC, State.writeReg64,
      RegFile.write, RegFile.read, neq 1 (by decide), neq 2 (by decide),
      neq 3 (by decide), neq 4 (by decide), neq 5 (by decide), s]

end Quic.AssignIDs.ARM64
