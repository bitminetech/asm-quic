import Proofs.QuicDerWrapRISCV64Body

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem addrZero (d : Address) : address d 0 = d := by
  simp [address, atOffset]

theorem bitsCount (l : Load .linuxRV) (s : Guest) :
    read64 s (address (key l s).args 8) = BitVec.ofNat 64 (key l s).count := by
  change _ = BitVec.ofNat 64 (read64 s (address (key l s).args 8)).toNat
  simp

theorem initialSource (l : Load .linuxRV) (s : Guest) :
    (key l s).src + read64 s (address (key l s).args 16) = input (key l s) := by
  simp [input, key, atOffset]

theorem initialDestination (l : Load .linuxRV) (s : Guest) :
    (key l s).dst + read64 s (address (key l s).args 24) = output (key l s) := by
  simp [output, key, atOffset]

structure PrefixState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 16)
  source : t.regs.get? .x10 = some (input (key l s))
  destination : t.regs.get? .x12 = some (output (key l s))
  written : t.regs.get? .x13 = some (key l s).written
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 (key l s).count)
  tag : t.regs.get? .x15 = some ((liveByte s s.machine (key l s).args).setWidth 64)
  initialDestination : t.regs.get? .x16 = some (output (key l s))
  mem : t.mem = s.machine.mem
  frame : MachineFrame s t

def prefixTrace (k : Public) : List Access :=
  [readAt k.entry 0 (address k.args 16) 8, event k.entry 2,
   readAt k.entry 4 (address k.args 24) 8, event k.entry 6,
   readAt k.entry 8 (address k.args 8) 8, readAt k.entry 10 k.args 1, event k.entry 14]

theorem readPrefix {l s} (h : Loaded l s) :
    ∃ t, Executes (prefixTrace (key l s)) s.machine t ∧ PrefixState l s t := by
  let b := l.actualEntry
  let k := key l s
  let n := BitVec.ofNat 64 k.count
  let wd := read64 s (address k.args 24)
  let ws := read64 s (address k.args 16)
  have ar : s.machine.regs.get? .x11 = some k.args := startReg h .x11 (by decide)
  have sp : s.machine.regs.get? .x10 = some k.src := startReg h .x10 (by decide)
  have dp : s.machine.regs.get? .x12 = some k.dst := startReg h .x12 (by decide)
  have wp : s.machine.regs.get? .x13 = some k.written := startReg h .x13 (by decide)
  have f := MachineFrame.refl s
  have al (off : Nat) (mul : off % 8 = 0) : (address k.args off).toNat % 8 = 0 := by
    have base := h.geometry.argsAligned
    change k.args.toNat % 8 = 0 at base
    simp [address, atOffset, BitVec.toNat_add]
    omega
  have scope (off : Nat) (member : off ∈ ([8,16,24] : List Nat)) :
      ReadScope k (address k.args off) 8 := Or.inl ⟨rfl, ⟨off,member,rfl⟩⟩
  let a := advance s.machine .x15 ws (address b 2)
  have at0 : s.machine.regs.get? .PC = some (address b 0) := by simpa only [addrZero] using h.pc
  have e0 : Executes [readAt b 0 (address k.args 16) 8] s.machine a := by
    exact stepRead h ReadAt.sourceOffset rfl f.1 at0 k.args (readX11 ar) (runX11 ar)
      (scope 16 (by decide)) (al 16 (by decide))
  have aF : MachineFrame s a := f.advance _ _ _ (by simp [ScratchRegister])
  have aSrc : a.regs.get? .x10 = some k.src := by simp [a, advance, read_put_other, sp]
  have aOffset : a.regs.get? .x15 = some ws := by simp [a, advance, read_put, read_put_other]
  let c := advance a .x10 (input k) (address b 4)
  have e2 : Executes [event b 2] a c := by
    simpa only [combine, show k.src + ws = input k from initialSource l s] using
      stepRegOp h RegOpAt.source rfl aF.1 (atAdvance _ _ _ _) k.src ws (runX10 aSrc) (runX15 aOffset)
  have cF : MachineFrame s c := aF.advance _ _ _ (by simp [ScratchRegister])
  have cArg : c.regs.get? .x11 = some k.args := by simp [c, a, advance, read_put_other, ar]
  let d := advance c .x15 wd (address b 6)
  have e4 : Executes [readAt b 4 (address k.args 24) 8] c d :=
    stepRead h ReadAt.destinationOffset rfl cF.1 (atAdvance _ _ _ _) k.args
      (readX11 cArg) (runX11 cArg) (scope 24 (by decide)) (al 24 (by decide))
  have dF : MachineFrame s d := cF.advance _ _ _ (by simp [ScratchRegister])
  have dDst : d.regs.get? .x12 = some k.dst := by simp [d,c,a,advance,read_put_other,dp]
  have dOffset : d.regs.get? .x15 = some wd := by simp [d,advance,read_put,read_put_other]
  let e := advance d .x12 (output k) (address b 8)
  have e6 : Executes [event b 6] d e := by
    simpa only [combine, show k.dst + wd = output k from initialDestination l s] using
      stepRegOp h RegOpAt.dest rfl dF.1 (atAdvance _ _ _ _) k.dst wd (runX12 dDst) (runX15 dOffset)
  have eF : MachineFrame s e := dF.advance _ _ _ (by simp [ScratchRegister])
  have eArg : e.regs.get? .x11 = some k.args := by simp [e,d,c,a,advance,read_put_other,ar]
  let g := advance e .x14 n (address b 10)
  have e8 : Executes [readAt b 8 (address k.args 8) 8] e g := by
    have exe : Executes [readAt b 8 (address k.args 8) 8] e
        (advance e .x14 (read64 s (address k.args 8)) (address b 10)) :=
      stepRead h ReadAt.count rfl eF.1 (atAdvance _ _ _ _) k.args (readX11 eArg) (runX11 eArg)
        (scope 8 (by decide)) (al 8 (by decide))
    rw [bitsCount l s] at exe
    exact exe
  have gF : MachineFrame s g := eF.advance _ _ _ (by simp [ScratchRegister])
  have gArg : g.regs.get? .x11 = some k.args := by simp [g,advance,read_put_other,eArg]
  let v := advance g .x15 ((liveByte s s.machine k.args).setWidth 64) (address b 14)
  have e10 : Executes [readAt b 10 k.args 1] g v := by
    have addr : k.args + sign_extend (m := 64) (0 : BitVec 12) = k.args := by
      change k.args + 0#64 = k.args
      simp
    have permit : ReadScope k (k.args + sign_extend (m := 64) (0 : BitVec 12)) 1 := by
      rw [addr]
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    have exe := stepRead h ReadAt.tag rfl gF.1 (atAdvance _ _ _ _) k.args (readX11 gArg) (runX11 gArg)
      permit (Nat.mod_one _)
    rw [addr] at exe
    exact exe
  have vF : MachineFrame s v := gF.advance _ _ _ (by simp [ScratchRegister])
  have vDst : v.regs.get? .x12 = some (output k) := by simp [v,g,e,advance,read_put,read_put_other]
  let t := advance v .x16 (output k) (address b 16)
  have e14 : Executes [event b 14] v t := by
    simpa only [combine, BitVec.zero_add] using
      stepRegOp h RegOpAt.save rfl vF.1 (atAdvance _ _ _ _) 0#64 (output k) (runZero _) (runX12 vDst)
  refine ⟨t, ((((((e0.append e2).append e4).append e6).append e8).append e10).append e14), ?_⟩
  refine ⟨atAdvance _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, rfl, vF.advance _ _ _ (by simp [ScratchRegister])⟩
  all_goals simp [t,v,g,e,d,c,a,advance,read_put,read_put_other,wp,n,k]

end Quic.DerWrap.RISCV64
