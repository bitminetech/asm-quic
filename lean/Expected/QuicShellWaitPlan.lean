import Expected.QuicShellTimePlan

namespace Quic.ShellTime.Wait
open Quic.Put24.Contract (Profile)

def beginPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 0 4 (.frame .write 0 16),
     cpu .wait .linuxArm p 4 4 .none,
     cpu .wait .linuxArm p 8 4 (.frame .write 16 16),
     cpu .wait .linuxArm p 12 4 (.frame .write 32 16),
     cpu .wait .linuxArm p 16 4 (.frame .write 48 16),
     cpu .wait .linuxArm p 20 4 (.frame .write 64 16),
     cpu .wait .linuxArm p 24 4 (.frame .write 80 16),
     cpu .wait .linuxArm p 28 4 .none,
     cpu .wait .linuxArm p 32 4 .deadline,
     cpu .wait .linuxArm p 36 4 .none,
     cpu .wait .linuxArm p 40 4 .none,
     cpu .wait .linuxArm p 44 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 0 2 .none,
     cpu .wait .linuxRV p 2 2 (.frame .write 0 8),
     cpu .wait .linuxRV p 4 2 (.frame .write 8 8),
     cpu .wait .linuxRV p 6 2 (.frame .write 16 8),
     cpu .wait .linuxRV p 8 2 (.frame .write 24 8),
     cpu .wait .linuxRV p 10 2 (.frame .write 32 8),
     cpu .wait .linuxRV p 12 2 (.frame .write 40 8),
     cpu .wait .linuxRV p 14 2 (.frame .write 48 8),
     cpu .wait .linuxRV p 16 2 (.frame .write 56 8),
     cpu .wait .linuxRV p 18 2 (.frame .write 64 8),
     cpu .wait .linuxRV p 20 2 (.frame .write 72 8),
     cpu .wait .linuxRV p 22 2 (.frame .write 80 8),
     cpu .wait .linuxRV p 24 2 (.frame .write 88 8),
     cpu .wait .linuxRV p 26 2 (.frame .write 96 8),
     cpu .wait .linuxRV p 28 2 .none,
     cpu .wait .linuxRV p 30 4 .deadline,
     cpu .wait .linuxRV p 34 2 .none,
     cpu .wait .linuxRV p 36 2 .none,
     cpu .wait .linuxRV p 38 4 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 0 1 (.frame .write 112 8),
     cpu .wait .linuxX86 p 1 1 (.frame .write 104 8),
     cpu .wait .linuxX86 p 2 2 (.frame .write 96 8),
     cpu .wait .linuxX86 p 4 2 (.frame .write 88 8),
     cpu .wait .linuxX86 p 6 2 (.frame .write 80 8),
     cpu .wait .linuxX86 p 8 2 (.frame .write 72 8),
     cpu .wait .linuxX86 p 10 4 .none,
     cpu .wait .linuxX86 p 14 3 .none,
     cpu .wait .linuxX86 p 17 3 .deadline,
     cpu .wait .linuxX86 p 20 5 .none,
     cpu .wait .linuxX86 p 25 5 .none,
     cpu .wait .linuxX86 p 30 5 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 0 4 (.frame .write 0 16),
     cpu .wait .macosArm p 4 4 .none,
     cpu .wait .macosArm p 8 4 (.frame .write 16 16),
     cpu .wait .macosArm p 12 4 (.frame .write 32 16),
     cpu .wait .macosArm p 16 4 (.frame .write 48 16),
     cpu .wait .macosArm p 20 4 (.frame .write 64 16),
     cpu .wait .macosArm p 24 4 (.frame .write 80 16),
     cpu .wait .macosArm p 28 4 .none,
     cpu .wait .macosArm p 32 4 .deadline,
     cpu .wait .macosArm p 36 4 .none,
     cpu .wait .macosArm p 40 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 0 1 (.frame .write 80 8),
     cpu .wait .macosX86 p 1 1 (.frame .write 72 8),
     cpu .wait .macosX86 p 2 2 (.frame .write 64 8),
     cpu .wait .macosX86 p 4 2 (.frame .write 56 8),
     cpu .wait .macosX86 p 6 2 (.frame .write 48 8),
     cpu .wait .macosX86 p 8 2 (.frame .write 40 8),
     cpu .wait .macosX86 p 10 4 .none,
     cpu .wait .macosX86 p 14 3 .none,
     cpu .wait .macosX86 p 17 3 .deadline,
     cpu .wait .macosX86 p 20 5 .none,
     cpu .wait .macosX86 p 25 5 .pushReturn]
  | .windowsArm =>
    [cpu .wait .windowsArm p 0 4 (.frame .write 0 16),
     cpu .wait .windowsArm p 4 4 .none,
     cpu .wait .windowsArm p 8 4 (.frame .write 16 16),
     cpu .wait .windowsArm p 12 4 (.frame .write 32 16),
     cpu .wait .windowsArm p 16 4 (.frame .write 48 16),
     cpu .wait .windowsArm p 20 4 (.frame .write 64 16),
     cpu .wait .windowsArm p 24 4 (.frame .write 80 16),
     cpu .wait .windowsArm p 28 4 .none,
     cpu .wait .windowsArm p 32 4 .deadline,
     cpu .wait .windowsArm p 36 4 .none,
     cpu .wait .windowsArm p 40 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 0 1 (.frame .write 160 8),
     cpu .wait .windowsX86 p 1 1 (.frame .write 152 8),
     cpu .wait .windowsX86 p 2 2 (.frame .write 144 8),
     cpu .wait .windowsX86 p 4 2 (.frame .write 136 8),
     cpu .wait .windowsX86 p 6 2 (.frame .write 128 8),
     cpu .wait .windowsX86 p 8 2 (.frame .write 120 8),
     cpu .wait .windowsX86 p 10 4 .none,
     cpu .wait .windowsX86 p 14 3 .none,
     cpu .wait .windowsX86 p 17 3 .deadline,
     cpu .wait .windowsX86 p 20 5 .none,
     cpu .wait .windowsX86 p 25 5 .pushReturn]

def monoPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [trap p 48 4 .monotonic]
  | .linuxRV =>
    [trap p 42 4 .monotonic]
  | .linuxX86 =>
    [trap p 35 2 .monotonic]
  | .macosArm =>
    [bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false,
     .native none .first .monotonic]
  | .macosX86 =>
    [bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true,
     .native none .first .monotonic]
  | .windowsArm =>
    [.native none .counter .monotonic]
  | .windowsX86 =>
    [.native none .counter .monotonic]

def monoTestPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 52 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 46 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 37 3 .none,
     cpu .wait .linuxX86 p 40 6 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 44 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 30 3 .none,
     cpu .wait .macosX86 p 33 2 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    []

def readPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 56 4 (.frame .read 144 16),
     cpu .wait .linuxArm p 60 4 .none,
     cpu .wait .linuxArm p 64 4 .none,
     cpu .wait .linuxArm p 68 4 .none,
     cpu .wait .linuxArm p 72 4 .none,
     cpu .wait .linuxArm p 76 4 .none,
     cpu .wait .linuxArm p 80 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 48 2 (.frame .read 160 8),
     cpu .wait .linuxRV p 50 2 (.frame .read 168 8),
     cpu .wait .linuxRV p 52 4 .none,
     cpu .wait .linuxRV p 56 4 .none,
     cpu .wait .linuxRV p 60 4 .none,
     cpu .wait .linuxRV p 64 4 .none,
     cpu .wait .linuxRV p 68 4 .none,
     cpu .wait .linuxRV p 72 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 46 9 (.frame .read 48 8),
     cpu .wait .linuxX86 p 55 5 (.frame .read 56 8),
     cpu .wait .linuxX86 p 60 2 .none,
     cpu .wait .linuxX86 p 62 6 .none,
     cpu .wait .linuxX86 p 68 3 .none,
     cpu .wait .linuxX86 p 71 3 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 48 4 .none,
     cpu .wait .macosArm p 52 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 35 2 .none,
     cpu .wait .macosX86 p 37 5 .none,
     cpu .wait .macosX86 p 42 3 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 44 4 (.frame .read 96 8)]
  | .windowsX86 =>
    []

def subtractPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 84 4 .none,
     cpu .wait .linuxArm p 88 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 74 4 .none,
     cpu .wait .linuxRV p 78 4 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 74 3 .none,
     cpu .wait .linuxX86 p 77 3 .none,
     cpu .wait .linuxX86 p 80 2 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 56 4 .none,
     cpu .wait .macosArm p 60 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 45 3 .none,
     cpu .wait .macosX86 p 48 3 .none,
     cpu .wait .macosX86 p 51 2 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 48 4 .none,
     cpu .wait .windowsArm p 52 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 30 3 .none,
     cpu .wait .windowsX86 p 33 5 (.frame .read 48 8),
     cpu .wait .windowsX86 p 38 2 .none]

def expiredPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    [cpu .wait .linuxRV p 82 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 82 2 .none]
  | .macosArm =>
    []
  | .macosX86 =>
    [cpu .wait .macosX86 p 53 2 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 40 2 .none]

def limitPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 92 4 .none,
     cpu .wait .linuxArm p 96 4 .none,
     cpu .wait .linuxArm p 100 4 .none,
     cpu .wait .linuxArm p 104 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 84 4 .none,
     cpu .wait .linuxRV p 88 4 .none,
     cpu .wait .linuxRV p 92 4 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 84 6 .none,
     cpu .wait .linuxX86 p 90 2 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 64 4 .none,
     cpu .wait .macosArm p 68 4 .none,
     cpu .wait .macosArm p 72 4 .none,
     cpu .wait .macosArm p 76 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 55 7 .none,
     cpu .wait .macosX86 p 62 2 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 56 4 .none,
     cpu .wait .windowsArm p 60 4 .none,
     cpu .wait .windowsArm p 64 4 .none,
     cpu .wait .windowsArm p 68 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 42 7 .none,
     cpu .wait .windowsX86 p 49 2 .none]

def clampPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    [cpu .wait .linuxRV p 96 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 92 5 .none]
  | .macosArm =>
    []
  | .macosX86 =>
    [cpu .wait .macosX86 p 64 5 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 51 5 .none]

def convertPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 108 4 .none,
     cpu .wait .linuxArm p 112 4 .none,
     cpu .wait .linuxArm p 116 4 .none,
     cpu .wait .linuxArm p 120 4 (.frame .write 128 16)]
  | .linuxRV =>
    [cpu .wait .linuxRV p 98 4 .none,
     cpu .wait .linuxRV p 102 4 .none,
     cpu .wait .linuxRV p 106 4 .none,
     cpu .wait .linuxRV p 110 2 (.frame .write 144 8),
     cpu .wait .linuxRV p 112 2 (.frame .write 152 8)]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 97 2 .none,
     cpu .wait .linuxX86 p 99 5 .none,
     cpu .wait .linuxX86 p 104 3 .none,
     cpu .wait .linuxX86 p 107 5 (.frame .write 32 8),
     cpu .wait .linuxX86 p 112 7 .none,
     cpu .wait .linuxX86 p 119 5 (.frame .write 40 8)]
  | .macosArm =>
    [cpu .wait .macosArm p 80 4 .none,
     cpu .wait .macosArm p 84 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 69 7 .none,
     cpu .wait .macosX86 p 76 2 .none,
     cpu .wait .macosX86 p 78 5 .none,
     cpu .wait .macosX86 p 83 3 .none,
     cpu .wait .macosX86 p 86 3 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 72 4 .none,
     cpu .wait .windowsArm p 76 4 .none,
     cpu .wait .windowsArm p 80 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 56 7 .none,
     cpu .wait .windowsX86 p 63 2 .none,
     cpu .wait .windowsX86 p 65 5 .none,
     cpu .wait .windowsX86 p 70 3 .none,
     cpu .wait .windowsX86 p 73 3 .none]

def countPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 124 4 (.buffer .read 8 8),
     cpu .wait .linuxArm p 128 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 114 4 (.buffer .read 8 8),
     cpu .wait .linuxRV p 118 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 124 4 (.buffer .read 8 8),
     cpu .wait .linuxX86 p 128 3 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 88 4 (.buffer .read 8 8),
     cpu .wait .macosArm p 92 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 89 4 (.buffer .read 8 8),
     cpu .wait .macosX86 p 93 3 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 84 4 (.buffer .read 8 8),
     cpu .wait .windowsArm p 88 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 76 4 (.buffer .read 8 8),
     cpu .wait .windowsX86 p 80 3 .none]

def testPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 132 4 .none,
     cpu .wait .linuxArm p 136 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 120 4 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 131 3 .none,
     cpu .wait .linuxX86 p 134 2 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 96 4 .none,
     cpu .wait .macosArm p 100 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 96 3 .none,
     cpu .wait .macosX86 p 99 2 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 92 4 .none,
     cpu .wait .windowsArm p 96 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 83 3 .none,
     cpu .wait .windowsX86 p 86 2 .none]

def slotPlan (p : Key) (i : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 140 4 .none,
     cpu .wait .linuxArm p 144 4 .none,
     cpu .wait .linuxArm p 148 4 (.buffer .read (16+40*i) 8),
     cpu .wait .linuxArm p 152 4 .none,
     cpu .wait .linuxArm p 156 4 .none,
     cpu .wait .linuxArm p 160 4 (.frame .write (96+8*i) 4),
     cpu .wait .linuxArm p 164 4 .none,
     cpu .wait .linuxArm p 168 4 (.frame .write (100+8*i) 4),
     cpu .wait .linuxArm p 172 4 .none,
     cpu .wait .linuxArm p 176 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 124 4 .none,
     cpu .wait .linuxRV p 128 4 .none,
     cpu .wait .linuxRV p 132 2 .none,
     cpu .wait .linuxRV p 134 4 (.buffer .read (16+40*i) 8),
     cpu .wait .linuxRV p 138 4 .none,
     cpu .wait .linuxRV p 142 4 .none,
     cpu .wait .linuxRV p 146 2 .none,
     cpu .wait .linuxRV p 148 4 (.frame .write (112+8*i) 4),
     cpu .wait .linuxRV p 152 2 .none,
     cpu .wait .linuxRV p 154 4 (.frame .write (116+8*i) 4),
     cpu .wait .linuxRV p 158 2 .none,
     cpu .wait .linuxRV p 160 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 136 4 .none,
     cpu .wait .linuxX86 p 140 5 (.buffer .read (16+40*i) 8),
     cpu .wait .linuxX86 p 145 4 (.frame .write (0+8*i) 4),
     cpu .wait .linuxX86 p 149 9 (.frame .write (4+8*i) 4),
     cpu .wait .linuxX86 p 158 3 .none,
     cpu .wait .linuxX86 p 161 2 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 104 4 .none,
     cpu .wait .macosArm p 108 4 .none,
     cpu .wait .macosArm p 112 4 (.buffer .read (16+40*i) 8),
     cpu .wait .macosArm p 116 4 .none,
     cpu .wait .macosArm p 120 4 .none,
     cpu .wait .macosArm p 124 4 (.frame .write (96+8*i) 4),
     cpu .wait .macosArm p 128 4 .none,
     cpu .wait .macosArm p 132 4 (.frame .write (100+8*i) 4),
     cpu .wait .macosArm p 136 4 .none,
     cpu .wait .macosArm p 140 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 101 4 .none,
     cpu .wait .macosX86 p 105 5 (.buffer .read (16+40*i) 8),
     cpu .wait .macosX86 p 110 4 (.frame .write (0+8*i) 4),
     cpu .wait .macosX86 p 114 9 (.frame .write (4+8*i) 4),
     cpu .wait .macosX86 p 123 3 .none,
     cpu .wait .macosX86 p 126 2 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 100 4 .none,
     cpu .wait .windowsArm p 104 4 .none,
     cpu .wait .windowsArm p 108 4 (.buffer .read (16+40*i) 8),
     cpu .wait .windowsArm p 112 4 .none,
     cpu .wait .windowsArm p 116 4 .none,
     cpu .wait .windowsArm p 120 4 (.frame .write (96+16*i) 8),
     cpu .wait .windowsArm p 124 4 .none,
     cpu .wait .windowsArm p 128 4 (.frame .write (104+16*i) 4),
     cpu .wait .windowsArm p 132 4 .none,
     cpu .wait .windowsArm p 136 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 88 4 .none,
     cpu .wait .windowsX86 p 92 5 (.buffer .read (16+40*i) 8),
     cpu .wait .windowsX86 p 97 3 .none,
     cpu .wait .windowsX86 p 100 4 .none,
     cpu .wait .windowsX86 p 104 5 (.frame .write (48+16*i) 8),
     cpu .wait .windowsX86 p 109 8 (.frame .write (56+16*i) 4),
     cpu .wait .windowsX86 p 117 3 .none,
     cpu .wait .windowsX86 p 120 2 .none]

def emptyPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    []
  | .linuxX86 =>
    []
  | .macosArm =>
    []
  | .macosX86 =>
    []
  | .windowsArm =>
    [cpu .wait .windowsArm p 140 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 122 3 .none,
     cpu .wait .windowsX86 p 125 2 .none]

def setupPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 180 4 .none,
     cpu .wait .linuxArm p 184 4 .none,
     cpu .wait .linuxArm p 188 4 .none,
     cpu .wait .linuxArm p 192 4 .none,
     cpu .wait .linuxArm p 196 4 .none,
     cpu .wait .linuxArm p 200 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 162 2 .none,
     cpu .wait .linuxRV p 164 2 .none,
     cpu .wait .linuxRV p 166 2 .none,
     cpu .wait .linuxRV p 168 2 .none,
     cpu .wait .linuxRV p 170 2 .none,
     cpu .wait .linuxRV p 172 4 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 163 4 .none,
     cpu .wait .linuxX86 p 167 3 .none,
     cpu .wait .linuxX86 p 170 5 .none,
     cpu .wait .linuxX86 p 175 3 .none,
     cpu .wait .linuxX86 p 178 6 .none,
     cpu .wait .linuxX86 p 184 5 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 144 4 .none,
     cpu .wait .macosArm p 148 4 .none,
     cpu .wait .macosArm p 152 4 .none,
     cpu .wait .macosArm p 156 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 128 4 .none,
     cpu .wait .macosX86 p 132 3 .none,
     cpu .wait .macosX86 p 135 3 .none,
     cpu .wait .macosX86 p 138 5 .pushReturn]
  | .windowsArm =>
    [cpu .wait .windowsArm p 144 4 .none,
     cpu .wait .windowsArm p 148 4 .none,
     cpu .wait .windowsArm p 152 4 .none,
     cpu .wait .windowsArm p 156 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 127 5 .none,
     cpu .wait .windowsX86 p 132 3 .none,
     cpu .wait .windowsX86 p 135 3 .none,
     cpu .wait .windowsX86 p 138 5 .pushReturn]

def pollPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [trap p 204 4 q]
  | .linuxRV =>
    [trap p 176 4 q]
  | .linuxX86 =>
    [trap p 189 2 q]
  | .macosArm =>
    [bridge p ⟨0x10001c598,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 0 4 false,
     bridge p ⟨0x10001c598,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 4 4 true,
     bridge p ⟨0x10001c598,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 8 4 false,
     .native none .second q]
  | .macosX86 =>
    [bridge p ⟨0x10001ea9c,[0xff,0x25,0xce,0x75,0x00,0x00],0x100026070⟩ 0 6 true,
     .native none .second q]
  | .windowsArm =>
    [bridge p ⟨0x14001dd4c,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 0 4 false,
     bridge p ⟨0x14001dd4c,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 4 4 true,
     bridge p ⟨0x14001dd4c,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 8 4 false,
     .native none .first q]
  | .windowsX86 =>
    [bridge p ⟨0x1400206c0,[0xff,0x25,0xd2,0x14,0x00,0x00],0x140021b98⟩ 0 6 true,
     .native none .first q]

def checkPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    []
  | .linuxX86 =>
    []
  | .macosArm =>
    []
  | .macosX86 =>
    []
  | .windowsArm =>
    [cpu .wait .windowsArm p 160 4 .none,
     cpu .wait .windowsArm p 164 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 143 3 .none,
     cpu .wait .windowsX86 p 146 2 .none]

def napPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    []
  | .linuxX86 =>
    []
  | .macosArm =>
    []
  | .macosX86 =>
    []
  | .windowsArm =>
    [cpu .wait .windowsArm p 168 4 .none,
     cpu .wait .windowsArm p 172 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 148 3 .none,
     cpu .wait .windowsX86 p 151 5 .pushReturn]

def pausePlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    []
  | .linuxRV =>
    []
  | .linuxX86 =>
    []
  | .macosArm =>
    []
  | .macosX86 =>
    []
  | .windowsArm =>
    [bridge p ⟨0x14001dca4,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 0 4 false,
     bridge p ⟨0x14001dca4,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 4 4 true,
     bridge p ⟨0x14001dca4,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 8 4 false,
     .native none .second q]
  | .windowsX86 =>
    [bridge p ⟨0x1400205e0,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021b68⟩ 0 6 true,
     .native none .second q]

def successPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 208 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 180 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 191 2 .none]
  | .macosArm =>
    [cpu .wait .macosArm p 160 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 143 2 .none]
  | .windowsArm =>
    [cpu .wait .windowsArm p 176 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 156 5 .none]

def restorePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .wait .linuxArm p 212 4 (.frame .read 80 16),
     cpu .wait .linuxArm p 216 4 (.frame .read 64 16),
     cpu .wait .linuxArm p 220 4 (.frame .read 48 16),
     cpu .wait .linuxArm p 224 4 (.frame .read 32 16),
     cpu .wait .linuxArm p 228 4 (.frame .read 16 16),
     cpu .wait .linuxArm p 232 4 (.frame .read 0 16),
     cpu .wait .linuxArm p 236 4 .none]
  | .linuxRV =>
    [cpu .wait .linuxRV p 182 2 (.frame .read 0 8),
     cpu .wait .linuxRV p 184 2 (.frame .read 8 8),
     cpu .wait .linuxRV p 186 2 (.frame .read 16 8),
     cpu .wait .linuxRV p 188 2 (.frame .read 24 8),
     cpu .wait .linuxRV p 190 2 (.frame .read 32 8),
     cpu .wait .linuxRV p 192 2 (.frame .read 40 8),
     cpu .wait .linuxRV p 194 2 (.frame .read 48 8),
     cpu .wait .linuxRV p 196 2 (.frame .read 56 8),
     cpu .wait .linuxRV p 198 2 (.frame .read 64 8),
     cpu .wait .linuxRV p 200 2 (.frame .read 72 8),
     cpu .wait .linuxRV p 202 2 (.frame .read 80 8),
     cpu .wait .linuxRV p 204 2 (.frame .read 88 8),
     cpu .wait .linuxRV p 206 2 (.frame .read 96 8),
     cpu .wait .linuxRV p 208 2 .none,
     cpu .wait .linuxRV p 210 2 .none]
  | .linuxX86 =>
    [cpu .wait .linuxX86 p 193 4 .none,
     cpu .wait .linuxX86 p 197 2 (.frame .read 72 8),
     cpu .wait .linuxX86 p 199 2 (.frame .read 80 8),
     cpu .wait .linuxX86 p 201 2 (.frame .read 88 8),
     cpu .wait .linuxX86 p 203 2 (.frame .read 96 8),
     cpu .wait .linuxX86 p 205 1 (.frame .read 104 8),
     cpu .wait .linuxX86 p 206 1 (.frame .read 112 8),
     cpu .wait .linuxX86 p 207 1 .popReturn]
  | .macosArm =>
    [cpu .wait .macosArm p 164 4 (.frame .read 80 16),
     cpu .wait .macosArm p 168 4 (.frame .read 64 16),
     cpu .wait .macosArm p 172 4 (.frame .read 48 16),
     cpu .wait .macosArm p 176 4 (.frame .read 32 16),
     cpu .wait .macosArm p 180 4 (.frame .read 16 16),
     cpu .wait .macosArm p 184 4 (.frame .read 0 16),
     cpu .wait .macosArm p 188 4 .none]
  | .macosX86 =>
    [cpu .wait .macosX86 p 145 4 .none,
     cpu .wait .macosX86 p 149 2 (.frame .read 40 8),
     cpu .wait .macosX86 p 151 2 (.frame .read 48 8),
     cpu .wait .macosX86 p 153 2 (.frame .read 56 8),
     cpu .wait .macosX86 p 155 2 (.frame .read 64 8),
     cpu .wait .macosX86 p 157 1 (.frame .read 72 8),
     cpu .wait .macosX86 p 158 1 (.frame .read 80 8),
     cpu .wait .macosX86 p 159 1 .popReturn]
  | .windowsArm =>
    [cpu .wait .windowsArm p 180 4 (.frame .read 80 16),
     cpu .wait .windowsArm p 184 4 (.frame .read 64 16),
     cpu .wait .windowsArm p 188 4 (.frame .read 48 16),
     cpu .wait .windowsArm p 192 4 (.frame .read 32 16),
     cpu .wait .windowsArm p 196 4 (.frame .read 16 16),
     cpu .wait .windowsArm p 200 4 (.frame .read 0 16),
     cpu .wait .windowsArm p 204 4 .none]
  | .windowsX86 =>
    [cpu .wait .windowsX86 p 161 4 .none,
     cpu .wait .windowsX86 p 165 2 (.frame .read 120 8),
     cpu .wait .windowsX86 p 167 2 (.frame .read 128 8),
     cpu .wait .windowsX86 p 169 2 (.frame .read 136 8),
     cpu .wait .windowsX86 p 171 2 (.frame .read 144 8),
     cpu .wait .windowsX86 p 173 1 (.frame .read 152 8),
     cpu .wait .windowsX86 p 174 1 (.frame .read 160 8),
     cpu .wait .windowsX86 p 175 1 .popReturn]


def finishPath (a : Profile) (p : Key) := successPlan p a ++ restorePlan p a

def micros (os : OS) : Public → Word
  | .time t => BitVec.ofNat 64 t.micros
  | .word n => if os = .macos then BitVec.ofNat 64 (n.toNat / 1000) else n
  | .counter r => ShellNow.result r
  | _ => 0

def durationPath (a : Profile) (p : Key) (deadline now : Word) :=
  readPlan p a ++ subtractPlan p a ++
    (if deadline < now then expiredPlan p a else []) ++ limitPlan p a ++
    (if deadline.toNat - now.toNat < 60000000 then [] else clampPlan p a) ++
    convertPlan p a ++ countPlan p a

def iterations (a : Profile) (p : Key) : Nat → List Action
  | 0 => []
  | i+1 => iterations a p i ++ testPlan p a ++ slotPlan p i a

def sockets : Query → Nat
  | .ppoll fds .. | .poll fds .. | .wsaPoll fds .. => fds.length
  | _ => 0

def napPath (a : Profile) (p : Key) (q : Query) := napPlan p a ++ pausePlan p q a

def dispatch (a : Profile) (p : Key) (q : Query) (qs : List (Query × Public)) :=
  (if platform a = .windows ∧ sockets q = 0 then napPath a p q else
    setupPlan p a ++ pollPlan p q a ++ checkPlan p a ++
      match qs with
      | [] => []
      | (next,_) :: _ => napPath a p next) ++ finishPath a p

def afterMono (a : Profile) (p : Key) (deadline now : Word) : List (Query × Public) → List Action
  | [] => finishPath a p
  | (q,_) :: qs =>
    durationPath a p deadline now ++ iterations a p (min (sockets q) 4) ++
      testPlan p a ++ emptyPlan p a ++ dispatch a p q qs

def plan (a : Profile) (p : Key) (deadline : Word) : List (Query × Public) → List Action
  | [] => []
  | (_,v) :: xs =>
    beginPlan p a ++ monoPlan p a ++ monoTestPlan p a ++
      afterMono a p deadline (micros (platform a) v) xs

end Quic.ShellTime.Wait
