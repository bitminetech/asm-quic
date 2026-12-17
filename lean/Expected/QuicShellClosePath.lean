import Expected.QuicShellCloseImage
import Expected.QuicHeapFreeContract

namespace Quic.ShellClose
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Profile)

def frameSize : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 96
  | .linuxRV => 112
  | .windowsX86 => 88
  | _ => 56

def Key.frame (p : Key) (a : Profile) := p.sp - BitVec.ofNat 64 (frameSize a)
def Key.body (p : Key) (a : Profile) : Region := ⟨p.entry,(image a).code.length⟩
def Key.context (p : Key) : Region := ⟨p.ctx,p.extent⟩
def Key.slot (p : Key) (i : Nat) := plus p.ctx (16 + 40*i)
def Key.saved (p : Key) (a : Profile) : Region := ⟨p.sp,a.stack⟩
def Key.stack (p : Key) (a : Profile) : Region :=
  ⟨p.frame a - BitVec.ofNat 64 (p.reserve + a.stack),p.reserve + a.stack + frameSize a⟩
def Stub.text (t : Stub) (p : Key) : Region := ⟨t.thunk+p.slide,t.code.length⟩
def Stub.cell (t : Stub) (p : Key) : Region := ⟨t.slot+p.slide,8⟩

variable {a : Profile}

def Key.localCode (p : Key) (a : Profile) (v : Address) :=
  (p.body a).Contains v ∨ ∃ t ∈ (image a).imports, (t.text p).Contains v
def Key.loader (p : Key) (a : Profile) (v : Address) :=
  ∃ t ∈ (image a).imports, (t.cell p).Contains v
def Key.nativeArea (p : Key) (a : Profile) (v : Address) :=
  (p.stack a).Contains v ∨ (platform a = .macos ∧ p.loader a v)
def Key.report (p : Key) (a : Profile) (i : Nat) : Region :=
  ⟨p.slot i + 8,if platform a = .macos then 4 else 8⟩
def Key.changed (p : Key) (a : Profile) (n : Nat) (v : Address) :=
  p.nativeArea a v ∨ (Region.mk (p.ctx+8) 8).Contains v ∨
  ∃ i < n, (p.report a i).Contains v

structure Geometry (a : Profile) (p : Key) : Prop where
  low : frameSize a + a.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.stack
  code : (p.body a).Valid
  imports : ∀ t ∈ (image a).imports, (t.text p).Valid ∧ (t.cell p).Valid ∧
    (p.body a).Disjoint (t.text p)
  context : p.context.Valid
  extent : 176 ≤ p.extent
  aligned : p.ctx.toNat % 8 = 0
  returns : ¬ p.localCode a p.ret
  protectedCode : ∀ v, p.localCode a v →
    ¬ (p.stack a).Contains v ∧ ¬ p.context.Contains v ∧ ¬ p.loader a v
  protectedSlot : ∀ v, p.loader a v → ¬ (p.stack a).Contains v ∧ ¬ p.context.Contains v
  protectedReturn : ∀ v, (p.saved a).Contains v →
    ¬ (p.stack a).Contains v ∧ ¬ p.context.Contains v ∧ ¬ p.loader a v
  apart : p.context.Disjoint (p.stack a)
  external : platform a ≠ .linux → ¬ p.localCode a p.closeAPI ∧ p.closeAPI ≠ p.ret
  second : platform a = .windows → ¬ p.localCode a p.cleanupAPI ∧
    p.cleanupAPI ≠ p.ret ∧ p.cleanupAPI ≠ p.closeAPI

def Safe (a : Profile) (p : Key) (ev : Event) :=
  (inside (p.body a) ev.pc ev.width ∨
    ∃ t ∈ (image a).imports, inside (t.text p) ev.pc ev.width) ∧
  ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack a) v n ∨ inside (p.saved a) v n ∨
        inside p.context v n ∨ ∃ t ∈ (image a).imports, inside (t.cell p) v n
    | (.write,v,n) => inside (p.stack a) v n ∨ inside p.context v n

inductive Action where
  | cpu (event : Event)
  | native (trap : Option Event) (request : Request)

def Action.safe (a : Profile) (p : Key) : Action → Prop
  | .cpu e | .native (some e) _ => Safe a p e
  | .native none _ => True

def Action.call : Action → Option Request
  | .cpu _ => none
  | .native _ q => some q

inductive Move (S : Type) where
  | cpu (event : Event) (state : S)
  | native (trap : Option Event) (request : Request)

structure Engine (S : Type) where
  pc : S → Option Address
  step : S → Option (Move S)
  ready : S → Request → Prop
  reply : S → Request → Word → S → Prop

variable {S : Type}

/-- Total execution up to the first return. Native operations branch over
    every allowed return word and every ABI-conforming successor state. -/
inductive Executes (os : OS) (eng : Engine S) (ret : Address) :
    S → List Action → (List Word → S → Prop) → Prop where
  | done {s post} (back : eng.pc s = some ret) (out : post [] s) :
      Executes os eng ret s [] post
  | step {s u e xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u))
      (tail : Executes os eng ret u xs post) :
      Executes os eng ret s (.cpu e :: xs) post
  | invoke {s ev q xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev q))
      (grants : eng.ready s q)
      (possible : ∀ v, Allowed os v → ∃ t, eng.reply s q v t)
      (resume : ∀ v, Allowed os v → ∀ t, eng.reply s q v t →
        Executes os eng ret t xs (fun vs z => post (v :: vs) z)) :
      Executes os eng ret s (.native ev q :: xs) post

/-- Concrete completed traces have no prescribed request list, branch
    choices, register results, instruction budget or final memory. -/
inductive Run (os : OS) (eng : Engine S) (ret : Address) :
    S → List Action → List Word → S → Prop where
  | done {s} (back : eng.pc s = some ret) : Run os eng ret s [] [] s
  | step {s u e xs vs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u)) (tail : Run os eng ret u xs vs t) :
      Run os eng ret s (.cpu e :: xs) vs t
  | invoke {s u ev q xs v vs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev q))
      (allowed : Allowed os v) (reply : eng.reply s q v u)
      (tail : Run os eng ret u xs vs t) :
      Run os eng ret s (.native ev q :: xs) (v :: vs) t

end Quic.ShellClose
