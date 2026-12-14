import Proofs.QuicStateSizeX86Finish

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.Layout.X86_64 (writeNOutside)
private theorem writeNByte (m : Mem) (p v : Address) (length i : Nat)
    (inside : i < length) (bound : length ≤ 8) :
    (m.writeN p v length).read (p + BitVec.ofNat 64 i) = (v >>> (8*i)).setWidth 8 := by
  induction length generalizing m p v i with
  | zero => omega
  | succ n ih =>
    change ((m.write p (v.setWidth 8)).writeN (p + 1) (v >>> 8) n).read _ = _
    cases i with
    | zero =>
      rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _,
        writeNOutside _ _ _ _ _ (fun j hj eq => by bv_omega), Mem.read_write_same]
      rfl
    | succ k =>
      rw [show p + BitVec.ofNat 64 (k + 1) = p + 1 + BitVec.ofNat 64 k by bv_omega,
        ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem readWordByte (m : Mem) (p v : Address) (i : Nat) (inside : i < 8) :
    (m.writeSize .q p v).read (p + BitVec.ofNat 64 i) = v.extractLsb' (8*i) 8 := by
  change (m.writeN p v 8).read (p + BitVec.ofNat 64 i) = _
  rw [writeNByte m p v 8 i inside (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]

private theorem toLE_extract (v : Address) (j : Nat) (h : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem value (e : Entry os l a) {t : Cpu} (mem : t.mem = finalMem l.actualEntry a.cpu) :
    (registered os).value l a t := by
  intro n hn
  change output (cfg a.cpu) = some n at hn
  have bound : n < 2^64 := by
    rcases outcomes (cfg a.cpu) with bad|⟨r,good,h⟩
    · simp [output,bad] at hn
    · simp [output,good] at hn
      exact hn ▸ h
  refine ⟨bound,?_⟩
  intro i hi
  change some (UInt8.ofBitVec (t.mem.read (a.cpu.regs.rsi + BitVec.ofNat 64 i))) = _
  rw [mem,finalMem,hn]
  dsimp only
  rw [readWordByte _ _ _ _ hi,← toLE_extract _ _ hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

theorem frame (e : Entry os l a) {t : Cpu} (mem : t.mem = finalMem l.actualEntry a.cpu) :
    (registered os).frame l a t := by
  intro v outside no
  change ¬ ((buffers l a).scratch os.profile).Contains v at outside
  rw [(stackEq l a).2] at outside
  change success (cfg a.cpu) = true → ¬ (outputRegion a.cpu).Contains v at no
  have f := safeAfter e (reference (cfg a.cpu))
  change some (UInt8.ofBitVec (t.mem.read v)) = some (UInt8.ofBitVec (a.cpu.mem.read v))
  rw [mem,finalMem]
  cases h : output (cfg a.cpu) with
  | none => exact congrArg (fun w => some (UInt8.ofBitVec w)) (f v outside)
  | some n =>
    have store : MemoryFrame (outputRegion a.cpu).Contains (laidOut l.actualEntry a.cpu (reference (cfg a.cpu)))
        ((laidOut l.actualEntry a.cpu (reference (cfg a.cpu))).writeSize .q (a.cpu.regs.rsi) (BitVec.ofNat 64 n)) :=
      .word _ _ _ (fun _ hi => inside e.geometry.outputValid hi)
    exact congrArg (fun w => some (UInt8.ofBitVec w))
      ((store v (no (by rw [success,h]; rfl))).trans (f v outside))


theorem past (e : Entry os l a) {u t : Cpu} {ok : Bool}
    (run : Fetched l.actualEntry u ((postPlan ok).map (Site.event os.profile (buffers l a))) t)
    (abi : savedFrame a.cpu t) :
    (registered os).leave l a u ((postPlan ok).map (Site.event os.profile (buffers l a))) t := by
  refine ⟨run,abi.1.trans e.ret,?_⟩
  intro ev hit eq
  obtain ⟨site,h,rfl⟩ := List.mem_map.mp hit
  have lim : ∀ x ∈ postPlan ok, x.offset < 75 := by cases ok <;> decide +kernel
  have same : addr l.actualEntry site.offset = resume l := by
    cases site with
    | mk off size data => cases data <;> simp [Site.event,buffers,addr] at eq ⊢ <;>
        first | exact eq | split at eq <;> exact eq
  have yes := textAt e (lim site h)
  rw [same,← e.ret] at yes
  exact e.geometry.outside _ (by exact List.mem_cons_self) yes

def bridge (os : OS) : Bridge (registered os) where
  checked := Quic.Layout.X86_64.equal os
  invariant := fun l a s => s = child l.actualEntry a.cpu
  geometry := fun _ _ e => e.geometry
  safe := by intro ok; cases os <;> cases ok <;> decide +kernel
  bound := by intro ok; cases os <;> cases ok <;> decide +kernel
  start := fun _ _ e => ⟨_,_,prepared e⟩
  setup := by
    intro l a tr s e run
    obtain ⟨trace,same⟩ := Segment.unique run (prepared e)
    subst s
    exact ⟨trace,ready e,rfl⟩
  finish := by
    intro l a s t e same _ out
    subst s
    obtain ⟨u,run,mem,ret,abi⟩ := finish e out
    have done := past e run abi
    refine ⟨⟨_,_,done⟩,?_⟩
    intro tr r leave
    obtain ⟨trace,eq⟩ := Segment.unique leave done
    subst r
    exact ⟨trace,abi,(congrArg some ret).trans out.status,value e mem,frame e mem⟩

theorem linux_equal : LinuxExpected := (bridge .linux).equal
theorem windows_equal : WindowsExpected := (bridge .windows).equal
theorem macos_equal : MacosExpected := (bridge .macos).equal

end Quic.StateSize.X86_64
