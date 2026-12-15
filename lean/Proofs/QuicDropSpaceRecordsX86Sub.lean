import Proofs.QuicDropSpaceRecordsX86Steps
import Proofs.QuicDropSpaceRecordsX86Cost
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Registered (sizeMask sizeBound)

theorem subt (h : Loop c (i+1) d s) (pc : s.rip = c.a.b.base+133)
    (x : Nat) (row : s.regs.r13 = w x) (small : x < 2^64) :
    ∃ t, Route c.a.b.base s (events (subRows c.key)) t ∧ Loop c (i+1) d t ∧
      t.regs.rdx = w (readWord d (flight c.a.q)) - w (packetSize x) ∧
      t.rip = c.a.b.base + (if readWord d (flight c.a.q) < packetSize x then 149 else 151) := by
  let t := along c.key (subRows c.key) s
  obtain ⟨run,next⟩ := h.go (subWalk c.key s pc h.rbx) (subSafe c) rfl rfl rfl rfl rfl rfl
  have val : s.mem.readSize .q (s.regs.rbx+2224) = w (readWord d (flight c.a.q)) := by
    rw [h.rbx]; exact h.mem.header (i := 2224) (by decide)
  have mask : s.regs.r13 &&& 65535#64 = w (packetSize x) := by rw [row,sizeMask small]
  refine ⟨t,run,next,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rbx+2224) - (s.regs.r13 &&& 65535#64) = _
    rw [val,mask]
  · change (if Cc.eval .ae (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+2224))
        (s.regs.r13 &&& 65535#64) s.flags) then c.a.b.base+151 else c.a.b.base+149) = _
    rw [val,mask,cmpAE,wn (readBound _ _),wn (sizeBound _)]
    by_cases lt : readWord d (flight c.a.q) < packetSize x <;> simp [lt]

theorem storeResult (h : Loop c (i+1) d s) (pc : s.rip = c.a.b.base+151)
    {n : Nat} (x : s.regs.rdx = w n) (small : n < 2^64) :
    ∃ t, Route c.a.b.base s (events (storeRows c.key)) t ∧
      Ready c (i+1) (writeWord d (flight c.a.q) n) t := by
  let t := along c.key (storeRows c.key) s
  obtain ⟨run,ok,st⟩ := h.toLive.go (storeWalk c.key s pc h.rbx) (storeSafe c)
  have fits : flight c.a.q+8 ≤ c.a.b.extent := by have := c.valid.room;unfold flight;omega
  have loc : s.regs.rbx+2224 = offset c.a.b.state (flight c.a.q) := by
    rw [h.rbx];exact Registered.add _ _ 2224
  have ctx : Context c (writeWord d (flight c.a.q) n) 6 t.mem := by
    change Context _ _ _ (s.mem.writeSize .q (s.regs.rbx+2224) s.regs.rdx)
    rw [loc,x];exact h.mem.store fits small
  exact ⟨t,run,⟨⟨⟨⟨ctx,ok,st,h.sp⟩,h.rbx,h.rbp,h.r15⟩,h.idx⟩,rfl⟩⟩

theorem deduct (h : Loop c (i+1) d s) (pc : s.rip = c.a.b.base+133)
    (x : Nat) (row : s.regs.r13 = w x) (small : x < 2^64)
    (paidOK : c.key.bytesInFlight - paid c.key i = readWord d (flight c.a.q)) :
    ∃ t, Route c.a.b.base s (debit c.key i (packetSize x)) t ∧
      Ready c (i+1) (writeWord d (flight c.a.q) (readWord d (flight c.a.q) - packetSize x)) t := by
  obtain ⟨u,p,g,y,ip⟩ := subt h pc x row small
  have bound := readBound d (flight c.a.q)
  have clip := Registered.subMask bound (sizeBound x)
  have le : w (packetSize x) ≤ w (readWord d (flight c.a.q)) ↔
      ¬readWord d (flight c.a.q) < packetSize x := by
    rw [BitVec.le_def,wn (sizeBound _),wn bound];omega
  rw [debit,paidOK]
  by_cases lt : readWord d (flight c.a.q) < packetSize x
  · rw [if_pos lt] at ip ⊢
    rw [if_neg (fun a => le.mp a lt)] at clip
    obtain ⟨f,z⟩ := g.go (resetWalk c.key u ip) (by simp [Safe,bare]) rfl rfl rfl rfl rfl rfl
    obtain ⟨t,route,next⟩ := storeResult z rfl clip (by omega)
    exact ⟨t,p.append (f.append route),next⟩
  · rw [if_neg lt] at ip ⊢
    rw [if_pos (le.mpr lt)] at clip
    obtain ⟨t,route,next⟩ := storeResult g ip (y.trans clip) (by omega)
    exact ⟨t,p.append ((Route.done _).append route),next⟩


end Quic.DropSpaceRecords.X86_64
