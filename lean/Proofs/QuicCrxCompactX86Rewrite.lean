import Proofs.QuicCrxCompactX86Slide

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem frameRegs {s t : State} (h : frame s t) :
    t.cpu.regs.rdi = s.cpu.regs.rdi ∧ t.cpu.regs.rsi = s.cpu.regs.rsi := by
  constructor
  · have q := congrArg (fun c : Cpu => c.regs.rdi) h.1
    exact q
  · have q := congrArg (fun c : Cpu => c.regs.rsi) h.1
    exact q

def shiftedView (space taken : Word) (n : Nat) (m : Bytes) : Bytes :=
  shiftRest space taken n 0 (shiftPair m (slotAt space 0) taken true)

def shouldRetire (space : Word) (m : Bytes) : Prop :=
  word m (offset (slotAt space 0) 8) = 0#64

instance (space : Word) (m : Bytes) : Decidable (shouldRetire space m) :=
  inferInstanceAs (Decidable (word m (offset (slotAt space 0) 8) = 0#64))

def rewriteView (space taken : Word) (n : Nat) (m : Bytes) : Bytes :=
  let adjusted := shiftedView space taken n m
  if shouldRetire space adjusted then
    slideRest space n 0 (encodeWord adjusted (offset space countOffset) (BitVec.ofNat 64 n))
  else adjusted

def rewriteTrace (base space taken : Word) (n : Nat) (m : Bytes) : List Observation :=
  shiftHeadTrace base (slotAt space 0) ++ shiftRestTrace base space n 0 ++
    retireTestTrace base space ++
    if shouldRetire space (shiftedView space taken n m) then
      retireCountTrace base space ++ slideRestTrace base space n 0 else []

theorem rewriteRanges {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 223)
    (spaceReg : u.cpu.regs.rdi = (key l s).space)
    (n : Nat) (bound : n ≤ 3) (count : u.cpu.regs.r8 = BitVec.ofNat 64 (n+1)) :
    let k := key l s
    ∃ t, Chain ((machine os).step l) u (rewriteTrace k.entry k.space u.cpu.regs.r9 n u.cpu.mem.read) t ∧
      t.cpu.rip = offset k.entry 330 ∧
      t.cpu.mem.read = rewriteView k.space u.cpu.regs.r9 n u.cpu.mem.read ∧
      t.cpu.ms = none ∧ Image k.entry t ∧ frame u t := by
  dsimp only
  let k := key l s
  let base := l.actualEntry
  let taken := u.cpu.regs.r9
  obtain ⟨a, arun, apc, aregs, amem, alive, aimage, aframe⟩ := shiftHead entry live image pc spaceReg
  have acount : a.cpu.regs.rcx = BitVec.ofNat 64 (n+1) := by rw [aregs]; exact count
  have aptr : a.cpu.regs.r10 = slotAt k.space 0 := by rw [aregs]; rfl
  obtain ⟨b, brun, bpc, bcount, bmem, blive, bimage, bframe⟩ :=
    shiftLoop entry n 0 (by omega) alive aimage apc acount aptr
  have bmem' : b.cpu.mem.read = shiftedView k.space taken n u.cpu.mem.read := by
    rw [bmem, amem, aregs]
    rfl
  have bcount' : b.cpu.regs.r8 = BitVec.ofNat 64 (n+1) := by rw [bcount, aregs]; exact count
  have bframe' := frameTrans aframe bframe
  have bspace := (frameRegs bframe').1.trans spaceReg
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cframe⟩ := retireTest entry blive bimage bpc
  have crun' : Chain ((machine os).step l) b (retireTestTrace base k.space) c := by
    simpa only [bspace] using crun
  have pre := chainAppend (chainAppend arun brun) crun'
  have cmem' : c.cpu.mem.read = shiftedView k.space taken n u.cpu.mem.read :=
    (congrArg Mem.read cmem).trans bmem'
  have cframe' := frameTrans bframe' cframe
  have cimage := frameImage bimage cmem cframe
  let retire := shouldRetire k.space (shiftedView k.space taken n u.cpu.mem.read)
  have branchPC : c.cpu.rip = offset base (if retire then 272 else 330) := by
    have q := cpc
    simpa only [bmem', bspace] using q
  by_cases dropping : retire
  · have start := branchPC.trans (congrArg (offset base) (if_pos dropping))
    have cspace : c.cpu.regs.rdi = k.space := by rw [cregs]; exact bspace
    obtain ⟨d, drun, dpc, dregs, dmem, dlive, dimage, dframe⟩ :=
      retireCount entry clive cimage start cspace
    have dec : d.cpu.regs.r8 = BitVec.ofNat 64 n := by
      rw [dregs, cregs, bcount', BitVec.ofNat_add]
      bv_omega
    have ptr : d.cpu.regs.r10 = slotAt k.space 0 := by rw [dregs]
    obtain ⟨t, trun, tpc, tmem, tlive, timage, tframe⟩ :=
      slideLoop entry n 0 (by omega) dlive dimage dpc dec ptr
    refine ⟨t, ?_, tpc, ?_, tlive, timage, frameTrans cframe' (frameTrans dframe tframe)⟩
    · unfold rewriteTrace
      rw [if_pos dropping]
      exact chainAppend pre (chainAppend drun trun)
    · unfold rewriteView
      rw [if_pos dropping, tmem, dmem, cmem', cregs, bcount', BitVec.ofNat_add]
      have eq : BitVec.ofNat 64 n + BitVec.ofNat 64 1 - 1 = BitVec.ofNat 64 n := by bv_omega
      rw [eq]
  · refine ⟨c, ?_, ?_, ?_, clive, cimage, cframe'⟩
    · unfold rewriteTrace
      rw [if_neg dropping, List.append_nil]
      exact pre
    · rw [branchPC, if_neg dropping]; rfl
    · unfold rewriteView
      rw [if_neg dropping]
      exact cmem'

end Quic.CrxCompact.X86_64
