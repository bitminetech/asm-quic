import Proofs.QuicStreamAckedRISCV64Read
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


theorem read_input (e : Loaded l a) {off dst d : Nat} (h : At (a := a) l s off)
    (site : off ∈ rvSites) (known : WritesReg dst)
    (ptr : HasWord s 11 (buffers a).request)
    (fit : d+8 ≤ 32) (align : d%8 = 0)
    (imm : BitVec 12) (enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .LOAD (imm,r 11,r (BitVec.ofNat 5 dst),false,8))
    (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 d)
    (offsets : off = 24 ∧ d = 0 ∨ off = 32 ∧ d = 8 ∨ off = 36 ∧ d = 16 ∨ off = 42 ∧ d = 24)
    (v : Address) (word : wordAt (bytes a s) ((buffers a).request + BitVec.ofNat 64 d) = v) :
    let p := buffers a
    let t := regStep l.actualEntry off s dst v
    Steps l.actualEntry [event p off [(.read,p.request + BitVec.ofNat 64 d,8)]] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  let p := buffers a
  obtain ⟨scope,valid⟩ := request_scope e d fit align
  have step := one_load8 (src := 11) e h site (by decide) known p.request ptr imm enc
    _ (by rw [eq]) scope
  have read := mappedWord (a := a) (s := s) valid rfl
  have obs : observe (address l.actualEntry off) off s =
      event p off [(.read,p.request + BitVec.ofNat 64 d,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have pt : reg s .x11 = p.request := by
      have value : s.regs.get? .x11 = some p.request := ptr
      rw [reg,value]; rfl
    rcases offsets with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [observe,pt]
  dsimp only at step
  rw [obs, read, word] at step
  exact step

theorem move_reg (e : Loaded l a) {off src dst : Nat} (h : At (a := a) l s off)
    (site : off ∈ rvSites) (known : ReadableReg src) (writes : WritesReg dst)
    (v : Address) (has : HasWord s src v)
    (enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .RTYPE (r (BitVec.ofNat 5 src),r 0,r (BitVec.ofNat 5 dst),.ADD)) :
    let t := regStep l.actualEntry off s dst v
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  have step := one_add (lhs := 0) e h site (by decide) known writes 0 v rfl has enc
  dsimp only at step
  rw [show (0 : Address) + v = v by simp] at step
  exact step

end Quic.StreamAcked.RISCV64
