import Proofs.QuicInitialInstallX86Sites
import Proofs.QuicInitialInstallX86Stack
namespace Quic.InitialInstall.X86_64
open Quic.Random (offset)
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val}


abbrev savesPC (n : Nat) := (instructions .currentUnix)[n]!.1
abbrev saveOp (n : Nat) := (instructions .currentUnix)[n]!.2
def saveLog (base sp : Val) : Nat → List Event
  | 0 => []
  | n+1 => saveLog base sp n ++ [⟨offset base (savesPC n), if n < 2 then 1 else 2,
      [(.write,sp - BitVec.ofNat 64 (8*n) - 8,8)]⟩]

theorem prologueImage (e : Entry os base s) (n : Nat) (fit : n ≤ 6) :
    readsImage (spills s n).read base (x86Image (win os)) := by
  apply imageKept e (t := afterPush .currentUnix s n)
  intro a sep
  have ha := sep.1
  apply prologueAway e n fit
  unfold stackFree outside at ha
  unfold outside
  omega

theorem saveStep (e : Entry os base s) (n : Nat) (fit : n < 6) :
    Path base (afterPush .currentUnix s n) [⟨offset base (savesPC n), if n < 2 then 1 else 2,
      [(.write,s.regs.rsp - BitVec.ofNat 64 (8*n) - 8,8)]⟩] (afterPush .currentUnix s (n+1)) := by
  let i : Fin 18 := ⟨n, by omega⟩
  have live : (afterPush .currentUnix s n).ms = none := e.running
  obtain ⟨instruction, offset⟩ := push_instruction (link := .currentUnix) n fit
  have readReg : (afterPush .currentUnix s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step (instructions .currentUnix)[i.val]!.2 (afterPush .currentUnix s n) = afterPush .currentUnix s (n + 1) := by
    change step (instructions .currentUnix)[n]!.2 _ = _
    rw [instruction, push_effect _ _ _ live, readReg]
    have nextPC : (afterPush .currentUnix s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush .currentUnix s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 (instructions .currentUnix)[n]!.1 + BitVec.ofNat 64 (if n < 2 then 1 else 2) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
      rfl
    rw [nextPC]
    change { (afterPush .currentUnix s n) with
      regs := { (afterPush .currentUnix s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush .currentUnix s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have pc : (afterPush .currentUnix s n).rip = base + BitVec.ofNat 64 (instructions .currentUnix)[i.val]!.1 := by
    change s.rip + _ = base + _
    rw [e.pc]

  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have site : savesPC n ∈ x86Sites := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have d : decode (((x86Image (win os)).drop (savesPC n)).take (width (savesPC n))) = some (saveOp n) := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec0 (win os)
    · exact dec1 (win os)
    · exact dec2 (win os)
    · exact dec4 (win os)
    · exact dec6 (win os)
    · exact dec8 (win os)
  have h := one (prologueImage e n (by omega)) site pc live d executed
  change Path base _ [observe _ (instructions .currentUnix)[n]!.2] _ at h
  rw [instruction,observe,pc] at h
  exact h

theorem savePath (e : Entry os base s) (n : Nat) (fit : n ≤ 6) :
    Path base s (saveLog base s.regs.rsp n) (afterPush .currentUnix s n) := by
  induction n with
  | zero =>
    have same : afterPush .currentUnix s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).trans (saveStep e n (by omega))



def adjust (s : Cpu) := op10 (afterPush .currentUnix s 6)

theorem prefixPath (e : Entry os base s) :
    Path base s (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) (adjust s) := by
  have pc : (afterPush .currentUnix s 6).rip = base+10 := congrArg (· + 10) e.pc
  exact (savePath e 6 (by decide)).trans
    (single10 (s := afterPush .currentUnix s 6) (prologueImage e 6 (by decide)) pc e.running)

end Quic.InitialInstall.X86_64
