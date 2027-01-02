package compared_numbers_binding

Color :: enum {
	Red,
	Green,
}

Index :: distinct int

LIMIT :: 8
LARGE :: 300
SMALL: u8 : 3
NAME :: "name"
HUGE :: 0xffff_ffff_ffff_ffff
RED :: Color.Red

many :: proc(i: int, j: Index, small: u8, f: f32, large: i128, color: Color, name: string, xs: []int, p: ^int) {
}

local :: proc(n: int) {
	{
		for i in 0 ..< n {
			_ = i
		}
		NAME :: 3
		LIMIT :: struct {}
		_ = NAME
	}
	for i in 0 ..< n {
		_ = i
	}
}
