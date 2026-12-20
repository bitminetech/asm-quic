import Proofs.QuicOnClientHelloX86KeyFitSites

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyFitLog (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2021,4,[]⟩,
   ⟨b.entry+2025,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+2030,6,[]⟩]

theorem keyFitScope (e : Loaded l a) : Scoped os.profile a.b (keyFitLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2021)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 2025) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 2030)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Cpu) {tag : Nat}
    (entry : ElementAt a s (afterField .shareLength) cur last xs ys q mark n)
    (key : TagAt a s tag) :
    ∃ t, Route engine os.profile a.b c ((keyFitLog os.profile a.b).map Observation.step) s t ∧
      (if xs.length < n then ScanAt a t 2464 q mark
       else ElementAt a t 2036 cur last xs ys q mark n ∧
        TagAt a t tag ∧ t.regs.rcx = cur + BitVec.ofNat 64 n) := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have eq : last.toNat < (cur + BitVec.ofNat 64 n).toNat ↔ xs.length < n := by
    rw [h.input.span.candidate room h.bound,← h.input.extent]
    omega
  have p0 : s.rip = a.b.entry + 2021 := f.pc
  have r0 := at_inst2021 e f.frame f.live p0
  let u := inst2021 s
  have p1 : u.rip = a.b.entry + 2025 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2025 (s := u) e f.frame f.live p1
  let v := inst2025 u
  have p2 : v.rip = a.b.entry + 2030 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst2030 (s := v) e f.frame f.live p2
  have addr : u.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u.regs.rsp = _ from f.sp];rfl
  have ptr : u.mem.readSize .q (u.regs.rsp+16) = last := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact entry.endPtr
  have path : Path engine os.profile a.b (keyFitLog os.profile a.b) s (inst2030 v) := by
    simpa [observe,keyFitLog,p0,p1,p2,Ea.addr,Ea.offset,Regs.get,← addr] using r0.append (r1.append r2)
  have flag : Cc.a.eval v.flags = decide (xs.length < n) := by
    change Cc.a.eval (Flags.sub .q (s.regs.rax+s.regs.rdx) (u.mem.readSize .q (u.regs.rsp+16)) u.flags) = _
    rw [unsignedHi,h.next,h.value,ptr]
    simp only [eq]
  have run := Route.block (c := c) path (keyFitScope e)
  rw [inst2030,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : v.rip + 6 + 428 = a.b.entry + 2464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : v.rip + 6 = a.b.entry + 2036 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.value,h.bound,h.limit⟩,
      entry.endPtr⟩,key,?_⟩
    change s.regs.rax+s.regs.rdx = _
    rw [h.next,h.value]

end Quic.OnClientHello.X86_64.Inner
