import Proofs.QuicRecvPNX86CalleeRun

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000

structure BodyReady (g : Guest) (s : Cpu) : Prop where
  live : s.ms = none
  working : WorkingMem g s.mem
  saved : SavedWords g s.mem
  stack : s.regs.rsp = bodyStack g

theorem ScanExit.ready {os : OS} {l : Load os.profile} {g : Guest} {route : Nat × Nat} {s : Cpu}
    (h : ScanExit l g route s) : BodyReady g s :=
  ⟨h.live, h.bounded.working, h.saved, h.stack⟩

theorem BodyReady.transport {g : Guest} {s t : Cpu} (h : BodyReady g s)
    (mem : t.mem = s.mem) (stack : t.regs.rsp = s.regs.rsp) (live : t.ms = s.ms) : BodyReady g t :=
  ⟨live.trans h.live, mem.symm ▸ h.working, mem.symm ▸ h.saved, stack.trans h.stack⟩

theorem storeFrameAt {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {disp off n : Nat} {src : GPR} (address : 8 + disp = off) (fits : off + 8 ≤ 40)
    (enc : row i = ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 disp}) (.reg src), n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1) :
    let t := storeWord s (addr (frame g.machine) off) (s.regs.get src) n
    Fragment l s [observe (row i) s] [] t ∧ BodyReady g t := by
  let t := storeWord s (addr (frame g.machine) off) (s.regs.get src) n
  have effect : step (row i) s = t := by
    rw [enc, storeReg _ _ _ _ _ ready.live]
    change storeWord s (addr s.regs.rsp disp) (s.regs.get src) n = t
    rw [ready.stack, bodyStack, address_add, address]
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc effect
  have noCalls : callsAt l (row i) s t = [] := by rw [enc]; rfl
  rw [noCalls] at ran
  exact ⟨ran, ready.live, keepWorking loaded ready.working
    (Or.inl (frameWordAddress loaded off (by omega))), savedAfterStore loaded ready.saved fits _, ready.stack⟩

theorem storeSpaceAt {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {dst src : GPR} {disp : Word} {n : Nat}
    (enc : row i = ⟨.mov .q (.mem {base := some dst, disp := disp}) (.reg src), n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1)
    (fit : Fits g.layout.spaceRegion (s.regs.get dst + disp) 8) :
    let t := storeWord s (s.regs.get dst + disp) (s.regs.get src) n
    Fragment l s [observe (row i) s] [] t ∧ BodyReady g t := by
  let t := storeWord s (s.regs.get dst + disp) (s.regs.get src) n
  have effect : step (row i) s = t := by rw [enc, storeReg _ _ _ _ _ ready.live]
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc effect
  have noCalls : callsAt l (row i) s t = [] := by rw [enc]; rfl
  rw [noCalls] at ran
  exact ⟨ran, ready.live, keepWorking loaded ready.working (Or.inr fit),
    spaceFitsSaved loaded ready.saved fit, ready.stack⟩

theorem jumpTo {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {d : Word} {n off : Nat} (enc : row i = ⟨.jmp (.rel d), n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1)
    (target : addr s.rip n + d = addr l.actualEntry off)
    (bound : off < Linked.recvX86.bytes.length) :
    let t := {s with rip := addr l.actualEntry off}
    Fragment l s [observe (row i) s] [] t ∧ BodyReady g t := by
  let t := {s with rip := addr l.actualEntry off}
  have effect : step (row i) s = t := by
    rw [enc, jumpAt s _ _ ready.live (target.symm ▸ receiverCanonical loaded bound), target]
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc effect
  have noCalls : callsAt l (row i) s t = [] := by rw [enc]; rfl
  rw [noCalls] at ran
  exact ⟨ran, ready.transport rfl rfl rfl⟩

theorem offsetPC {s : Cpu} {b : Address} {i n j : Nat} (pc : s.rip = addr b i)
    (sum : i+n = j) : addr s.rip n = addr b j := by rw [pc, address_add, sum]

theorem directPC {s : Cpu} {b : Address} {i n j : Nat} {d : Word} (pc : s.rip = addr b i)
    (sum : BitVec.ofNat 64 (i+n) + d = BitVec.ofNat 64 j) :
    addr s.rip n + d = addr b j := by
  rw [pc, address_add]
  unfold addr
  rw [BitVec.add_assoc, sum]

theorem moveBody {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {dst src : GPR} {n : Nat} (enc : row i = ⟨.mov .q (.reg dst) (.reg src), n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1) :
    Fragment l s [observe (row i) s] [] (move s dst (s.regs.get src) n) := by
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc
    (show step (row i) s = move s dst (s.regs.get src) n by rw [enc, moveReg _ _ _ _ ready.live])
  have noCalls : callsAt l (row i) s (move s dst (s.regs.get src) n) = [] := by rw [enc]; rfl
  rwa [noCalls] at ran

theorem loadBody {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {dst src : GPR} {d : Word} {n : Nat} (enc : row i = ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1) :
    Fragment l s [observe (row i) s] [] (move s dst (s.mem.readSize .q (s.regs.get src + d)) n) := by
  let t := move s dst (s.mem.readSize .q (s.regs.get src + d)) n
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc
    (show step (row i) s = t by rw [enc, loadWord _ _ _ _ _ ready.live])
  have noCalls : callsAt l (row i) s t = [] := by rw [enc]; rfl
  rwa [noCalls] at ran

theorem leaBody {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) {i : Fin receiverEncodings.length}
    {dst src : GPR} {d : Word} {n : Nat} (enc : row i = ⟨.lea .q dst {base := some src, disp := d}, n⟩)
    (pc : s.rip = addr l.actualEntry receiverEncodings[i].1) :
    Fragment l s [observe (row i) s] [] (move s dst (s.regs.get src + d) n) := by
  let t := move s dst (s.regs.get src + d) n
  have ran := one loaded i (workingRecv loaded ready.working) ready.live pc
    (show step (row i) s = t by rw [enc, leaWord _ _ _ _ _ ready.live])
  have noCalls : callsAt l (row i) s t = [] := by rw [enc]; rfl
  rwa [noCalls] at ran

end Quic.RecvPN.X86_64
