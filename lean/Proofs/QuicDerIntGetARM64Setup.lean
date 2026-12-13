import Proofs.QuicDerIntGetARM64Body

set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def setupSites (p : Public) : List Nat :=
  if p.lengthOctet = 33 then [37, 38, 39, 40, 41, 42, 43, 44, 45, 46]
  else [37, 38, 39, 40, 41, 44, 45, 46]

def setupTrace (p : Public) : List Access :=
  (setupSites p).map (fun i => if i = 39 then writeAt p.entry 156 p.next 8 else event p.entry (4*i))

private theorem subtractWords (n k : Nat) (bound : n < 2^64) (ordered : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  apply BitVec.eq_of_toNat_eq
  have kmax : k < 2^64 := by omega
  have ord : BitVec.ofNat 64 k ≤ BitVec.ofNat 64 n := BitVec.le_def.mpr (by
    simpa [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt kmax] using ordered)
  rw [BitVec.toNat_sub_of_le ord]
  simp [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt kmax, Nat.mod_eq_of_lt (by omega : n-k < 2^64)]

private theorem nextAddress (a : Address) (i : Nat) :
    address a i + 1#64 = address a (i+1) := by
  simpa only [address] using address_add a i 1

private theorem ofNat_zero (n : Nat) (bound : n < 2^64) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt bound]

theorem setup {os : OS} {l : Load os.profile} {g : Guest} {s : State}
    (h : Loaded os l g) (p := key (os := os) l g.state)
    (same : p = key (os := os) l g.state := by rfl)
    (sgn : Bool) (accepted : path p = .accepted sgn)
    (inv : PrefixResult p g.state s) (mem : s.mem = g.state.mem) (live : s.status = .Running) :
    ∃ t, Executes p.entry (setupTrace p) s t ∧ Frame s t ∧
      t.status = .Running ∧ ZeroState p g.state.mem 0 t := by
  subst p
  let p := key (os := os) l g.state
  change path p = .accepted sgn at accepted
  change PrefixResult p g.state s at inv
  have pc : s.pc = site p.entry 37 := by simpa [accepted, StopPC] using inv.pc
  have start := inv.start sgn accepted
  have width := inv.width sgn accepted
  have src := inv.input sgn accepted
  have dest := inv.magnitude
  have next := inv.next
  have link := inv.link
  change s.regs.regs 8#5 = _ at start
  change s.regs.regs 10#5 = _ at width
  change s.regs.regs 0#5 = _ at src
  change s.regs.regs 3#5 = _ at dest
  change s.regs.regs 2#5 = _ at next
  change s.regs.regs 30#5 = _ at link
  obtain ⟨cap, _, positive, countBound, _, _, _⟩ := path_accept p sgn accepted
  have fit := Nat.le_trans cap h.geometry.declaredNext
  have write : s.mem.canWrite p.next 8 = true := mem ▸ h.nextWritable fit
  have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
  have frame := (nextMemFrame h fit (BitVec.ofNat 64 p.endOffset)).mono
    (fun a ha => Or.inl (contains_mono fit ha) : ∀ a, nextRange p a → OutputRange p g.extents a)
  have img' : HasImage p.entry (s.mem.write64 p.next (BitVec.ofNat 64 p.endOffset)) := by
    rw [mem]
    exact frame.image h
  have off : BitVec.ofNat 64 p.start + BitVec.ofNat 64 p.lengthOctet + 2#64 =
      BitVec.ofNat 64 p.endOffset := by
    rw [Public.endOffset, Nat.add_right_comm p.start 2 p.lengthOctet]
    simp [BitVec.ofNat_add]
  have lenBound : p.lengthOctet < 2^64 := Nat.lt_trans (p.octet 1).toNat_lt (by decide)
  have wnat : (BitVec.ofNat 64 p.lengthOctet).toNat = p.lengthOctet := by simp [Nat.mod_eq_of_lt lenBound]
  have zword : 32#64 - BitVec.ofNat 64 p.copyCount = BitVec.ofNat 64 p.zeroCount :=
    subtractWords 32 p.copyCount (by decide) countBound
  have zbound : p.zeroCount ≤ 32 := Nat.sub_le _ _
  have ztest := ofNat_zero p.zeroCount (by omega : p.zeroCount < 2^64)
  by_cases padded : p.lengthOctet = 33
  · rw [padded] at off
    have count : p.copyCount = 32 := by simp [Public.copyCount, Public.skip, padded]
    have zero : p.zeroCount = 0 := by simp [Public.zeroCount, count]
    have src' : address p.input (p.start + 2) + 1#64 = address p.input p.copyOffset := by
      simp [nextAddress, Public.copyOffset, Public.skip, padded]
    have ready : BlockReady p.entry (setupSites p) s := by
      simp [setupSites, padded, BlockReady, allowed, scalar, use, r64, State.setPC, State.setMem,
        State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        pc, start, width, next, off, img, img', write, wnat, address_zero]
      all_goals exact img'
    obtain ⟨run, fr, finalLive⟩ := blockExec ready live
    have obs : blockTrace p.entry (setupSites p) s = setupTrace p := by
      simp [setupSites, setupTrace, padded, blockTrace, observation, scalar, use, r64,
        State.setPC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, width, next, wnat, address_zero]
    rw [obs] at run
    refine ⟨_, run, fr, finalLive, ?_⟩
    change ZeroState p g.state.mem 0 (along p.entry (setupSites p) s)
    constructor <;>
      simp [setupSites, padded, along, scalar, use, r64, State.setPC, State.setMem,
        State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        start, width, next, link, src, src', dest, zero, count, off, mem, writtenMem, nextMem, address_zero]
    all_goals exact off
  · have count : p.copyCount = p.lengthOctet := by simp [Public.copyCount, Public.skip, padded]
    rw [count] at zword
    have src' : address p.input (p.start + 2) = address p.input p.copyOffset := by
      simp [Public.copyOffset, Public.skip, padded]
    have ready : BlockReady p.entry (setupSites p) s := by
      simp [setupSites, padded, BlockReady, allowed, scalar, use, r64, State.setPC, State.setMem,
        State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        pc, start, width, next, off, img, img', write, wnat, address_zero]
    obtain ⟨run, fr, finalLive⟩ := blockExec ready live
    have obs : blockTrace p.entry (setupSites p) s = setupTrace p := by
      simp [setupSites, setupTrace, padded, blockTrace, observation, scalar, use, r64,
        State.setPC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, width, next, wnat, address_zero]
    rw [obs] at run
    refine ⟨_, run, fr, finalLive, ?_⟩
    change ZeroState p g.state.mem 0 (along p.entry (setupSites p) s)
    by_cases zero : p.zeroCount = 0
    · have no : ¬ 0 < p.zeroCount := by omega
      constructor <;>
        simp [setupSites, padded, along, scalar, use, r64, State.setPC, State.setMem,
          State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
          start, width, next, link, src, src', dest, wnat, count, zword, ztest, zero, no,
          off, mem, writtenMem, nextMem, address_zero]
    · have yes : 0 < p.zeroCount := by omega
      constructor <;>
        simp [setupSites, padded, along, scalar, use, r64, State.setPC, State.setMem,
          State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
          start, width, next, link, src, src', dest, wnat, count, zword, ztest, zero, yes,
          off, mem, writtenMem, nextMem, address_zero]

end Quic.DerIntGet.ARM64
