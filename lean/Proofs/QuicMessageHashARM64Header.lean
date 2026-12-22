import Proofs.QuicMessageHashARM64Data
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


structure At (base : Address) (s t : State) (i k : Nat) : Prop where
  pc : t.pc = offset base (4*i)
  live : t.status = .Running
  sp : t.sp = stack s
  bp : tls t = tls s
  stable : Stable s t.mem
  out : Output s t.mem k

variable {i k : Nat}

theorem At.align (h : At base s t i k) (e : Entry base delta s) : t.spAligned = true := by
  have a := e.hash.aligned
  simpa [State.spAligned,h.sp,seed] using a

theorem At.nextPC (h : At base s t i k) : t.pc+4 = offset base (4*(i+1)) := by
  rw [h.pc,show 4*(i+1) = 4*i+4 by omega]
  exact addOffset base (4*i) 4

theorem At.run (h : At base s t i k) (e : Entry base delta s) (fit : i < 50) {op : Instr}
    (d : Arm64.decode words[i]! = some op) (exec : (program base).evalInst op t = u) :
    Path base t [observe base i t] u :=
  one (h.stable.code e) fit h.pc h.live d exec

def headerLog (base a : Address) : List Event :=
  [⟨base+36,4,[]⟩,⟨base+40,4,[(.write,a+728,1)]⟩,⟨base+44,4,[]⟩,
    ⟨base+48,4,[(.write,a+729,1)]⟩,⟨base+52,4,[(.write,a+730,1)]⟩,
    ⟨base+56,4,[]⟩,⟨base+60,4,[(.write,a+731,1)]⟩]

theorem headerPath (e : Entry base delta s) (r : Resumed base s t) :
    ∃ u, Path base t (headerLog base (tls s)) u ∧ At base s u 16 4 := by
  let v9 := t
  have h9 : At base s v9 9 0 := ⟨r.pc,r.live,r.sp,r.bp,startStable e r,beginCopy r.source⟩
  have p9 := h9.run e (by decide) dec9 (op9_eq _ _)
  let v10 := op9 v9
  have h10 : At base s v10 10 0 :=
    ⟨h9.nextPC,r.live,r.sp,r.bp,h9.stable,h9.out⟩
  have addr10 : reg v10 20+728 = tls s+728 := by
    change tls t+728 = _
    rw [r.bp]
  have g10 : v10.mem.canWrite (reg v10 20+728) 1 = true := by
    rw [addr10]
    exact h10.stable.write (e.writeHeader 0 (by decide))
  have p10 := h10.run e (by decide) dec10 (op10_eq _ _ g10)
  change Path base v10 [⟨base+40,4,[(.write,reg v10 20+728,1)]⟩] (op10 v10) at p10
  rw [addr10] at p10
  let v11 := op10 v10
  have data11 : Stable s v11.mem ∧ Output s v11.mem 1 := by
    change Stable s (v10.mem.write8 (reg v10 20+728) ((reg v10 9).setWidth 8)) ∧
      Output s (v10.mem.write8 (reg v10 20+728) ((reg v10 9).setWidth 8)) _
    rw [addr10]
    exact headerOne h10.stable h10.out (by decide) rfl
  have h11 : At base s v11 11 1 :=
    ⟨h10.nextPC,r.live,r.sp,r.bp,data11.1,data11.2⟩
  have p11 := h11.run e (by decide) dec11 (op11_eq _ _)
  let v12 := op11 v11
  have h12 : At base s v12 12 1 :=
    ⟨h11.nextPC,r.live,r.sp,r.bp,h11.stable,h11.out⟩
  have addr12 : reg v12 9+1 = tls s+729 := by
    change tls t+728+1 = _
    rw [r.bp,BitVec.add_assoc];rfl
  have g12 : v12.mem.canWrite (reg v12 9+1) 1 = true := by
    rw [addr12]
    exact h12.stable.write (e.writeHeader 1 (by decide))
  have p12 := h12.run e (by decide) dec12 (op12_eq _ _ g12)
  change Path base v12 [⟨base+48,4,[(.write,reg v12 9+1,1)]⟩] (op12 v12) at p12
  rw [addr12] at p12
  let v13 := op12 v12
  have data13 : Stable s v13.mem ∧ Output s v13.mem 2 := by
    change Stable s (v12.mem.write8 (reg v12 9+1) (0)) ∧
      Output s (v12.mem.write8 (reg v12 9+1) (0)) _
    rw [addr12]
    exact headerOne h12.stable h12.out (by decide) rfl
  have h13 : At base s v13 13 2 :=
    ⟨h12.nextPC,r.live,r.sp,r.bp,data13.1,data13.2⟩
  have addr13 : reg v13 9+2 = tls s+730 := by
    change tls t+728+2 = _
    rw [r.bp,BitVec.add_assoc];rfl
  have g13 : v13.mem.canWrite (reg v13 9+2) 1 = true := by
    rw [addr13]
    exact h13.stable.write (e.writeHeader 2 (by decide))
  have p13 := h13.run e (by decide) dec13 (op13_eq _ _ g13)
  change Path base v13 [⟨base+52,4,[(.write,reg v13 9+2,1)]⟩] (op13 v13) at p13
  rw [addr13] at p13
  let v14 := op13 v13
  have data14 : Stable s v14.mem ∧ Output s v14.mem 3 := by
    change Stable s (v13.mem.write8 (reg v13 9+2) (0)) ∧
      Output s (v13.mem.write8 (reg v13 9+2) (0)) _
    rw [addr13]
    exact headerOne h13.stable h13.out (by decide) rfl
  have h14 : At base s v14 14 3 :=
    ⟨h13.nextPC,r.live,r.sp,r.bp,data14.1,data14.2⟩
  have p14 := h14.run e (by decide) dec14 (op14_eq _ _)
  let v15 := op14 v14
  have h15 : At base s v15 15 3 :=
    ⟨h14.nextPC,r.live,r.sp,r.bp,h14.stable,h14.out⟩
  have addr15 : reg v15 20+731 = tls s+731 := by
    change tls t+731 = _
    rw [r.bp]
  have g15 : v15.mem.canWrite (reg v15 20+731) 1 = true := by
    rw [addr15]
    exact h15.stable.write (e.writeHeader 3 (by decide))
  have p15 := h15.run e (by decide) dec15 (op15_eq _ _ g15)
  change Path base v15 [⟨base+60,4,[(.write,reg v15 20+731,1)]⟩] (op15 v15) at p15
  rw [addr15] at p15
  let v16 := op15 v15
  have data16 : Stable s v16.mem ∧ Output s v16.mem 4 := by
    change Stable s (v15.mem.write8 (reg v15 20+731) ((reg v15 9).setWidth 8)) ∧
      Output s (v15.mem.write8 (reg v15 20+731) ((reg v15 9).setWidth 8)) _
    rw [addr15]
    exact headerOne h15.stable h15.out (by decide) rfl
  have h16 : At base s v16 16 4 :=
    ⟨h15.nextPC,r.live,r.sp,r.bp,data16.1,data16.2⟩
  exact ⟨v16,p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans p15))))),h16⟩

#print axioms headerPath
end Quic.MessageHash.ARM64
