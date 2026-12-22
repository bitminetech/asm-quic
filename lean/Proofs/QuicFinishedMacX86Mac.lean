import Proofs.QuicFinishedMacX86Reload
import Proofs.QuicFinishedMacX86Direct

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect collect_size)
open Quic.HkdfExtract (input Filled encoded block valid)

theorem encode (e : Entry os base s) (hi : k+24 < 1824)
    (h : Header (m.readSize .q) (spot s k)) :
    Crypto.HMACSHA256.EncodedByteList (Crypto.X86_64.byteView m) (spot s k)
      (block (some (collect m.read (spot s (k+24)) 32))) := by
  have ne : spot s (k+24) ≠ 0 := by
    intro bad
    have nat := e.stack.index hi
    rw [show atByte (bottom s) (k+24) = 0 from bad] at nat
    simp at nat
  have eq : input m.read (spot s (k+24)) = some (collect m.read (spot s (k+24)) 32) := if_neg ne
  rw [← eq]
  apply encoded
  · constructor
    · rw [← Crypto.X86_64.byteView_read64];exact h.size
    · rw [← Crypto.X86_64.byteView_read64];exact h.off
    · rw [← Crypto.X86_64.byteView_read64];exact h.len
  · unfold spot
    rw [plus]
    exact Filled.copy ne (fun _ _ => rfl)

theorem call238 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+238)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1440)
    (can : canonical (hmacPC (win os) base) = true) :
    Path base t [⟨base+238,5,[(.write,spot s 1440-8,8)]⟩]
      (invoke s t (hmacPC (win os) base) (base+243)) := by
  have ret : t.rip+5#64 = base+243 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+243+(if win os then (-60275 : Val) else 57517) = hmacPC (win os) base := by
    unfold hmacPC Quic.ExpandLabel.X86_64.hmacPC expandPC
    cases win os <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have dec := dec238 (win os)
  have eq : (if win os then (⟨.call (.rel (-60275)),5⟩ : Instr) else ⟨.call (.rel 57517),5⟩) =
      ⟨.call (.rel (if win os then -60275 else 57517)),5⟩ := by cases win os <;> rfl
  rw [eq] at dec
  have p := one (s:=t) (off:=238) code (by decide +kernel) pc live dec
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

def macLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+217,5,[]⟩,⟨base+222,5,[]⟩,⟨base+227,8,[]⟩,⟨base+235,3,[]⟩,
   ⟨base+238,5,[(.write,spot s 1440-8,8)]⟩]

structure MacArgs (base : Val) (os : OS) (s t : Cpu) : Prop where
  pc : t.rip = hmacPC (win os) base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1432
  dst : t.regs.rcx = s.regs.rsi
  key : t.regs.rdi = spot s 1472
  message : t.regs.rsi = spot s 1528
  scratch : t.regs.rdx = spot s 1584
  size : t.mem.readSize .q (spot s 1584) = 160
  ret : t.mem.readSize .q (spot s 1432) = base+243
  data : Packed base s t.mem

theorem Scratch.push (h : Scratch base s t) (e : Entry os base s)
    (can : canonical (hmacPC (win os) base) = true) :
    ∃ u, Path base t (macLog base s) u ∧ MacArgs base os s u := by
  have code := h.data.code e
  have pc217 : t.rip = base+217 := h.pc
  have p217 := single217 (s:=t) code pc217 h.live
  let z222 := op217 t
  have pc222 : z222.rip = base+222 := by
    change t.rip+5 = _
    rw [pc217,BitVec.add_assoc];rfl
  have p222 := single222 (s:=z222) code pc222 h.live
  let z227 := op222 z222
  have pc227 : z227.rip = base+227 := by
    change z222.rip+5 = _
    rw [pc222,BitVec.add_assoc];rfl
  have p227 := single227 (s:=z227) code pc227 h.live
  let z235 := op227 z227
  have pc235 : z235.rip = base+235 := by
    change z227.rip+8 = _
    rw [pc227,BitVec.add_assoc];rfl
  have p235 := single235 (s:=z235) code pc235 h.live
  let z238 := op235 z235
  have pc238 : z238.rip = base+238 := by
    change z235.rip+3 = _
    rw [pc235,BitVec.add_assoc];rfl
  have q := call238 (os:=os) (s:=s) (t:=z238) code pc238 h.live h.sp can
  have d := stored t.mem s e (base+243) (i:=1432) (by decide)
  refine ⟨invoke s z238 (hmacPC (win os) base) (base+243),
    p217.trans (p222.trans (p227.trans (p235.trans q))),rfl,h.live,h.df,rfl,h.dst,?_,?_,?_,
    (wordKept e d (k:=1584) (by decide) (by decide) (by decide)).trans h.size,
    read_write_word t.mem _ _,h.data.keep e d (by decide) (by decide)⟩
  · change t.regs.rsp+32 = _
    rw [h.sp];exact plus _ 1440 32
  · change t.regs.rsp+88 = _
    rw [h.sp];exact plus _ 1440 88
  · change t.regs.rsp+144 = _
    rw [h.sp];exact plus _ 1440 144

end Quic.FinishedMac.X86_64
